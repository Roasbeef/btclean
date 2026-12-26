import BtcLean.Impl.ISA.RV64.EngineBuilt

/-!
# The engine for a witness program inside P2SH on RV64

btcd's `NewEngine` has set the P2SH mark and has stored the version and the program of the
redeem script. It then sets up the tokenizer and the transaction.

Checked claims:

* `nested_holds`: the engine holds the P2SH mark, the version and the slice of the program.
* `AtTokenizerWith.nestedReady`: the constructor reaches the test for a witness program with
  this engine.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt ver ptr n c : Word} {s : State}

/-- The engine with the mark and the program, before the tokenizer is set up. -/
def nestedStacks (vm pair len : Word) (r : Nat → Word) (main alt ver ptr n c : Word) : Memory :=
  BuildWitness.stored (mark (stacksModel vm pair len r main alt) vm) vm ver ptr n c

/-- The engine before the lookup of the spent output. -/
def nestedModel (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt ver ptr n c : Word) : Memory :=
  storeLE 8 (txCopy m (tokenizer (nestedStacks vm pair len r main alt ver ptr n c)
    vm (if len = 0 then r 10 else script) (if len = 0 then r 11 else len)
      (if len = 0 then r 12 else cap)) vm (r 13)) (vm + 72) (r 14)

/-- The engine that the constructor returns for a witness program inside P2SH. -/
def nestedEngine (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt ver ptr n c : Word) : Memory :=
  withoutOutputs (nestedModel m vm pair script len cap r main alt ver ptr n c) vm

/-- The four words of the program. -/
private theorem nestedStacks_words (k : Fin 4) :
    readLE (nestedStacks vm pair len r main alt ver ptr n c) (vm + word (384 + 8 * k.val)) 8 =
      words ver ptr n c k := by
  fin_cases k <;>
    simp (disch := decide) only [nestedStacks, BuildWitness.stored, word, words,
      DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat] <;> rfl

/-- The engine holds the mark, the version and the slice of the program, with every list of
spent outputs. -/
theorem nestedModel_holds {q size spare : Word} :
    Fields m r vm pair script len cap main alt true (words ver ptr n c)
      (withOutputs (nestedModel m vm pair script len cap r main alt ver ptr n c) vm q size
        spare) := by
  refine (finished_holds (model := nestedStacks vm pair len r main alt ver ptr n c)
    (fun off k fits low apart => ?_) ?_ nestedStacks_words).outputs
  · have away (o : Word) (w : Nat) (lo : 384 ≤ o.toNat ∧ o.toNat + w ≤ 416 ∨ o = 82 ∧ w = 1) :
        DisjointRead (vm + o) w (vm + off) k := fun i hi => by
      rw [BitVec.add_assoc, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      have := vm.isLt
      rcases lo with lo | ⟨rfl, rfl⟩
      · omega
      · change 1 ≤ (2 ^ 64 - (vm.toNat + 82) % 2 ^ 64 + _) % 2 ^ 64
        omega
    rw [nestedStacks, BuildWitness.stored]
    iterate 4 rw [(away _ 8 (.inl (by decide))).read_store]
    rw [mark, (away _ 1 (.inr ⟨rfl, rfl⟩)).read_store]
  · simp (disch := decide) only [nestedStacks, BuildWitness.stored, DisjointRead.read_field]
    simp [mark, readByte, storeLE]

/-- The engine that the constructor returns holds them. -/
theorem nested_holds :
    Fields m r vm pair script len cap main alt true (words ver ptr n c)
      (nestedEngine m vm pair script len cap r main alt ver ptr n c) :=
  nestedModel_holds

/-- The engine has a pointer to the program. -/
theorem nestedModel_some (some' : ptr ≠ 0) :
    readLE (nestedModel m vm pair script len cap r main alt ver ptr n c) (vm + 392) 8 ≠ 0 := by
  have held := (nested_holds (m := m) (r := r) (vm := vm) (pair := pair) (script := script)
    (len := len) (cap := cap) (main := main) (alt := alt) (ver := ver) (ptr := ptr) (n := n)
    (c := c)).program 1
  change readLE _ (vm + 392) 8 = ptr at held
  simp (disch := decide) only [nestedEngine, withoutOutputs, withOutputs,
    DisjointRead.read_field] at held
  rw [held]
  exact some'

/-- The constructor sets up the tokenizer and copies the transaction. Then it is ready to
look for the spent output. -/
theorem AtTokenizerWith.nestedReady
    (h : AtTokenizerWith (nestedStacks vm pair len r main alt ver ptr n c)
      p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 13)) :
    CheckedArrives p s (fun t =>
      ReadyWith (nestedModel m vm pair script len cap r main alt ver ptr n c) p live sp vm pair m r
        script len cap main alt t ∧ t.regs 10 = r 13 ∧ t.regs 11 = r 14) := by
  have index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) := by
    obtain ⟨_, _, _, _, _, _, data⟩ := h
    simp (disch := decide) only [data.bytes.read, nestedStacks, BuildWitness.stored, mark,
      DisjointRead.read_field]
    exact (stacksModel_headers vm pair len r main alt).2.1
  obtain ⟨u, run, copy⟩ := h.initialize (h.select index env) env
  obtain ⟨v, stores, ready⟩ := copy.finishArgs env src
  exact ⟨v, run.trans stores, ready⟩

end BtcLean.Impl.ISA.RV64.NewEngine
