import BtcLean.Impl.ISA.RV64.EngineBuilt

/-!
# The engine for a witness program inside P2SH on RV64

btcd's `NewEngine` has set the P2SH mark and has stored the version and the program of the
redeem script. It then sets up the tokenizer and the transaction.

Checked claims:

* `nested_holds`: the engine holds the P2SH mark, the version and the slice of the program.
* `AtTokenizerWith.finishNested`: with a hash cache and a nil fetcher, the constructor
  returns this engine and a nil error.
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

/-- The engine that the constructor returns for a witness program inside P2SH. -/
def nestedEngine (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt ver ptr n c : Word) : Memory :=
  withoutOutputs (storeLE 8 (txCopy m (tokenizer (nestedStacks vm pair len r main alt ver ptr n c)
    vm (if len = 0 then r 10 else script) (if len = 0 then r 11 else len)
      (if len = 0 then r 12 else cap)) vm (r 13)) (vm + 72) (r 14)) vm

/-- The four words of the program. -/
private theorem nestedStacks_words (k : Fin 4) :
    readLE (nestedStacks vm pair len r main alt ver ptr n c) (vm + word (384 + 8 * k.val)) 8 =
      words ver ptr n c k := by
  fin_cases k <;>
    simp (disch := decide) only [nestedStacks, BuildWitness.stored, word, words,
      DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat] <;> rfl

/-- The engine holds the mark, the version and the slice of the program. -/
theorem nested_holds :
    Fields m r vm pair script len cap main alt true (words ver ptr n c)
      (nestedEngine m vm pair script len cap r main alt ver ptr n c) := by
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

/-- With the mark and the program in the engine, a hash cache and a nil fetcher, the
constructor returns the engine and a nil error. -/
theorem AtTokenizerWith.finishNested
    (h : AtTokenizerWith (nestedStacks vm pair len r main alt ver ptr n c)
      p live sp vm pair m r script len cap main alt s)
    (some' : ptr ≠ 0) (cache : r 17 ≠ 0) (fetcher : r 9 = 0) (env : Setup p live sp m)
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (code : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (read : Span p.readable (lookup sp) 168) (write : Span p.writable (lookup sp) 168)
    (guard : DataAccess p.readable (r 27 + 16) 8) (stable : Span live (r 27 + 16) 8)
    (apart : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat) (src : Transaction p live sp (r 13))
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1) :
    ∃ before t, CheckedTrace p s before ∧ (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧
      CheckedStep p before t ∧
      SuccessWith (nestedEngine m vm pair script len cap r main alt ver ptr n c) p live sp vm pair
        m r script len cap main alt t ∧
      Fields m r vm pair script len cap main alt true (words ver ptr n c) t.mem := by
  have index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) := by
    obtain ⟨_, _, _, _, _, _, data⟩ := h
    simp (disch := decide) only [data.bytes.read, nestedStacks, BuildWitness.stored, mark,
      DisjointRead.read_field]
    exact (stacksModel_headers vm pair len r main alt).2.1
  obtain ⟨u, run, copy⟩ := h.initialize (h.select index env) env
  obtain ⟨v, stores, ready⟩ := copy.finish env src
  have stays : readLE (storeLE 8 (txCopy m (tokenizer (nestedStacks vm pair len r main alt
      ver ptr n c) vm (if len = 0 then r 10 else script) (if len = 0 then r 11 else len)
        (if len = 0 then r 12 else cap)) vm (r 13)) (vm + 72) (r 14)) (vm + 392) 8 ≠ 0 := by
    have held := (nested_holds (m := m) (r := r) (vm := vm) (pair := pair) (script := script)
      (len := len) (cap := cap) (main := main) (alt := alt) (ver := ver) (ptr := ptr) (n := n)
      (c := c)).program 1
    change readLE _ (vm + 392) 8 = ptr at held
    simp (disch := decide) only [nestedEngine, withoutOutputs, withOutputs,
      DisjointRead.read_field] at held
    simp (disch := decide) only [DisjointRead.read_field]
    rw [held]
    exact some'
  obtain ⟨before, out, tail, ret, last, ok⟩ := ready.finishProgram stays cache fetcher env free
    engine array code read write guard stable apart room stack even
  exact ⟨before, out, run.trans (stores.trans tail), ret, last, ok,
    nested_holds.same ok.2.2.2.2.2.2.2.2.2.bytes⟩

end BtcLean.Impl.ISA.RV64.NewEngine
