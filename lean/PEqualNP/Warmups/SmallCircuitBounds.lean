import PEqualNP.Defs.MetaComplexity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD

namespace PEqualNP.Warmups

open CircuitLowerBounds MetaComplexity

private def permitted (op : GateOp) : Prop :=
  op = .and ∨ op = .or ∨ op = .not

private def gateTable {width : ℕ} (op : GateOp) (reads : List (BitVec width)) :
    BitVec width :=
  match op with
  | .and => reads.foldr (· &&& ·) (~~~0)
  | .or => reads.foldr (· ||| ·) 0
  | .not => ~~~(reads.headD 0)
  | _ => 0

private theorem gateTable_bit {width index : ℕ} (hi : index < width)
    {op : GateOp} (h : permitted op) (reads : List (BitVec width)) :
    (gateTable op reads).getLsbD index =
      op.eval (reads.map fun word => word.getLsbD index) := by
  rcases h with rfl | rfl | rfl
  · induction reads with
    | nil => simp [gateTable, GateOp.eval, hi]
    | cons word rest ih =>
      simpa [gateTable, GateOp.eval] using
        congrArg (fun bit : Bool => word.getLsbD index && bit) ih
  · induction reads with
    | nil => simp [gateTable, GateOp.eval]
    | cons word rest ih =>
      simpa [gateTable, GateOp.eval] using
        congrArg (fun bit : Bool => word.getLsbD index || bit) ih
  · cases reads <;> simp [gateTable, GateOp.eval, hi]

private def readsOf {width : ℕ} (words : List (BitVec width)) (g : Gate) :
    List (BitVec width) :=
  g.inputs.map fun i => words.getD i 0

private def addGate {width : ℕ} (words : List (BitVec width)) (g : Gate) :
    List (BitVec width) :=
  words ++ [gateTable g.op (readsOf words g)]

private def allowedFrom {width : ℕ} (words : List (BitVec width)) :
    List (BitVec width) :=
  let available := 0 :: words
  ([0, ~~~0] ++ available.flatMap (fun a =>
    [a, ~~~a] ++ available.flatMap (fun b => [a &&& b, a ||| b]))).eraseDups

private theorem getD_available {width : ℕ} (words : List (BitVec width)) (i : ℕ) :
    words.getD i 0 ∈ 0 :: words := by
  induction words generalizing i with
  | nil => simp
  | cons word rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem allowed_gate {width : ℕ} (words : List (BitVec width))
    (g : Gate) (hg : permitted g.op) (arity : g.inputs.length ≤ 2) :
    gateTable g.op (readsOf words g) ∈ allowedFrom words := by
  have constant (z : BitVec width) (hz : z ∈ [0, ~~~0]) :
      z ∈ allowedFrom words := by
    simp only [allowedFrom, List.mem_eraseDups, List.mem_append]
    exact Or.inl hz
  have unary (a z : BitVec width) (ha : a ∈ 0 :: words)
      (hz : z ∈ [a, ~~~a]) : z ∈ allowedFrom words := by
    simp only [allowedFrom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨a, ha, Or.inl hz⟩
  have binary (a b z : BitVec width) (ha : a ∈ 0 :: words) (hb : b ∈ 0 :: words)
      (hz : z ∈ [a &&& b, a ||| b]) : z ∈ allowedFrom words := by
    simp only [allowedFrom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨a, ha, Or.inr ⟨b, hb, hz⟩⟩
  obtain ⟨op, indices⟩ := g
  change permitted op at hg
  change indices.length ≤ 2 at arity
  rcases indices with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
  · rcases hg with rfl | rfl | rfl <;> apply constant <;> simp [readsOf, gateTable]
  · rcases hg with rfl | rfl | rfl <;>
      apply unary (words.getD i 0) _ (getD_available words i) <;>
      simp [readsOf, gateTable]
  · rcases hg with rfl | rfl | rfl
    · apply binary (words.getD i 0) (words.getD j 0) _
        (getD_available words i) (getD_available words j)
      simp [readsOf, gateTable]
    · apply binary (words.getD i 0) (words.getD j 0) _
        (getD_available words i) (getD_available words j)
      simp [readsOf, gateTable]
    · apply unary (words.getD i 0) _ (getD_available words i)
      simp [readsOf, gateTable]
  · simp at arity

-- Enumerate the truth tables of all gates that can be appended, with an early exit
-- for a target already on an input wire, an earlier gate, or a missing output wire.
private def search {width : ℕ} (goal : BitVec width) :
    ℕ → List (BitVec width) → Bool
  | 0, words => (0 :: words).contains goal
  | k + 1, words => (0 :: words).contains goal ||
      (allowedFrom words).any fun next => search goal k (words ++ [next])

private theorem search_complete {width : ℕ} (words : List (BitVec width))
    (gates : List Gate) (output : ℕ)
    (ok : ∀ g ∈ gates, permitted g.op ∧ g.inputs.length ≤ 2) :
    search ((gates.foldl addGate words).getD output 0) gates.length words = true := by
  induction gates generalizing words with
  | nil => exact List.contains_iff_mem.mpr (getD_available words output)
  | cons g rest ih =>
    have hg := ok g (by simp)
    have ht := ih (addGate words g) (fun h hh => ok h (by simp [hh]))
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    exact ⟨_, allowed_gate words g hg.1 hg.2, ht⟩

private def decode {width : ℕ} (row : ℕ) (words : List (BitVec width)) : List Bool :=
  words.map fun word => word.getLsbD row

private theorem decode_getD {width : ℕ} (row : ℕ) (words : List (BitVec width)) (i : ℕ) :
    (decode row words).getD i false = (words.getD i 0).getLsbD row := by
  simpa [decode] using (List.getD_map (l := words) (d := 0) (n := i)
    (fun word => word.getLsbD row))

private theorem decode_fold {width row : ℕ} (hr : row < width)
    (words : List (BitVec width)) (gates : List Gate)
    (ok : ∀ g ∈ gates, permitted g.op) :
    decode row (gates.foldl addGate words) =
      gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (decode row words) := by
  induction gates generalizing words with
  | nil => rfl
  | cons g rest ih =>
    have hg := ok g (by simp)
    have step : decode row (addGate words g) = decode row words ++
        [g.op.eval (g.inputs.map fun i => (decode row words).getD i false)] := by
      have reads : (readsOf words g).map (fun word => word.getLsbD row) =
          g.inputs.map (fun i => (decode row words).getD i false) := by
        simp only [readsOf, List.map_map, decode_getD]
        rfl
      simp only [decode, addGate, List.map_append, List.map_cons, List.map_nil,
        gateTable_bit hr hg]
      exact congrArg (fun bits => decode row words ++ [g.op.eval bits]) reads
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun h hh => ok h (by simp [hh])), step]

private def inputAt (n : ℕ) (row : Fin (2 ^ n)) (i : Fin n) : Bool :=
  row.val.testBit i.val

private theorem no_small_circuit {n limit : ℕ} (f : (Fin n → Bool) → Bool)
    (words : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (sources : ∀ row : Fin (2 ^ n), decode row.val words = List.ofFn (inputAt n row))
    (target : ∀ row : Fin (2 ^ n), goal.getLsbD row.val = f (inputAt n row))
    (excluded : ∀ k : Fin (limit + 1), search goal k.val words = false) :
    ¬HasCircuitSize n f limit := by
  rintro ⟨c, valid, small, represents⟩
  have ok (g : Gate) (hg : g ∈ c.gates) : permitted g.op ∧ g.inputs.length ≤ 2 := by
    simpa [permitted] using valid g hg
  have result : (c.gates.foldl addGate words).getD c.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro row hr
    rw [← decode_getD, target ⟨row, hr⟩, decode_fold hr words c.gates
      (fun g hg => (ok g hg).1), sources ⟨row, hr⟩]
    exact represents (inputAt n ⟨row, hr⟩)
  have present := search_complete words c.gates c.output ok
  rw [result, excluded ⟨c.gates.length, Nat.lt_succ_of_le small⟩] at present
  contradiction

def xor2 (x : Fin 2 → Bool) : Bool := Bool.xor (x 0) (x 1)

def majority3 (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

def pairedAnd4 (x : Fin 4 → Bool) : Bool := (x 0 && x 1) || (x 2 && x 3)

private def xorCircuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 4]⟩], 5⟩

private def majorityCircuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩], 6⟩

private def pairedAndCircuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩], 6⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem xor2_minimum :
    HasCircuitSize 2 xor2 4 ∧ ¬HasCircuitSize 2 xor2 3 := by
  constructor
  · refine ⟨xorCircuit, ?_, by decide, ?_⟩
    · simp [xorCircuit, FanInTwo]
    · decide +kernel
  · refine no_small_circuit xor2 [10, 12] 6 ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem majority3_minimum :
    HasCircuitSize 3 majority3 4 ∧ ¬HasCircuitSize 3 majority3 3 := by
  constructor
  · refine ⟨majorityCircuit, ?_, by decide, ?_⟩
    · simp [majorityCircuit, FanInTwo]
    · decide +kernel
  · refine no_small_circuit majority3 [170, 204, 240] 232 ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pairedAnd4_minimum :
    HasCircuitSize 4 pairedAnd4 3 ∧ ¬HasCircuitSize 4 pairedAnd4 2 := by
  constructor
  · refine ⟨pairedAndCircuit, ?_, by decide, ?_⟩
    · simp [pairedAndCircuit, FanInTwo]
    · decide +kernel
  · refine no_small_circuit pairedAnd4 [43690, 52428, 61680, 65280] 63624 ?_ ?_ ?_ <;>
      decide +kernel

end PEqualNP.Warmups
