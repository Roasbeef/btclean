import BtcLean.Impl.ISA.X86.PayToHashMoved

/-!
  # The state of a P2SH spend between two opcodes on x86-64

  Checked claims:
  * Each opcode keeps the saved copy of the stack, the fixed fields of the
    engine and the entry of the redeem script.
  * The loop goes from the end of one opcode to the start of the next one.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {H : GoHeap} {I J K : Word → Prop} {k : Site} {c d : Cursor} {u : State}
  {v : View} {first m heap : Memory} {cost extra : Nat} {xs ys old : List (List UInt8)}

/-- The items on the stack, the saved copy of an earlier stack, and the fixed
fields of the engine, at the inputs `J` and the memory `m` of a spend that
started with `I` and `first`. -/
structure Stands (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (J : Word → Prop)
    (m : Memory) : Prop where
  /-- The main stack. -/
  on : On p J k c xs m
  /-- The fixed fields of the engine. -/
  fixed : Holds m k.vm v.fixed
  /-- The headers of the saved stack. -/
  copy : Span p.readable v.saved.1 (24 * old.length) ∧ Span J v.saved.1 (24 * old.length)
  /-- The saved stack. -/
  kept : Stack p J v.saved.1 old m
  /-- The steps from the start of the spend. -/
  moved : Moved p H I J cost first m
  /-- The script is an input. -/
  text : Span J c.data c.bytes.length
  /-- The entry of the third script. -/
  place : c.index = 2 → (Span p.readable (v.list + 48) 24 ∧ Span J (v.list + 48) 24) ∧
    (v.list + 48).toNat % 8 = 0 ∧
      RV64.NewEngine.SliceAt m (v.list + 48) c.data (word c.bytes.length) c.cap

/-- The premises of a signature check in the redeem script. -/
theorem Stands.third (h : Stands p H I first k c xs old v cost J m) (index : c.index = 2)
    (sep : v.separator = 0) : Third p J k.vm v.list c m :=
  have ⟨slot, even, header⟩ := h.place index
  { table := h.fixed (128, 8, v.list) (by simp)
    separator := (h.fixed (168, 8, v.separator) (by simp)).trans sep
    legacy := h.fixed (392, 8, 0) (by simp)
    slot := slot
    even := even
    header := header
    text := h.text }

/-- Opcodes keep all of this. -/
theorem Stands.along (h : Stands p H I first k c xs old v cost J m) (on : On p K k d ys heap)
    (t : Trail p H k.vm J K extra m heap)
    (script : d.data = c.data ∧ d.cap = c.cap ∧ d.index = c.index ∧ d.bytes = c.bytes) :
    Stands p H I first k d ys old v (cost + extra) K heap where
  on := on
  fixed := View.along h.fixed t
  copy := ⟨h.copy.1, h.copy.2.mono t.more⟩
  kept := h.kept.after t.more t.same (t.moved.words h.copy.2)
  moved := h.moved.trans t.moved
  text := by rw [script.1, script.2.2.2]; exact h.text.mono t.more
  place index := by
    obtain ⟨slot, even, header⟩ := h.place (script.2.2.1.symm.trans index)
    rw [script.1, script.2.1, script.2.2.2]
    refine ⟨⟨slot.1, slot.2.mono t.more⟩, even, ?_⟩
    simpa only [word, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (t.moved.words slot.2).header (k := 0) (by decide)
        (by simpa only [word, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using header)

/-- The loop is at an opcode. -/
def Here (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (t : State) : Prop :=
  ∃ J, Ready p H J k c t ∧ Stands p H I first k c xs old v cost J t.mem

/-- The loop is behind an opcode, which returned nil. -/
def Gone (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (t : State) : Prop :=
  ∃ J, Passed p H J k c t ∧ Stands p H I first k c xs old v cost J t.mem

/-- The result of an opcode. -/
theorem Stands.went (h : Stands p H I first k c xs old v cost J m)
    (t : Went p H J k d ys extra m u)
    (script : d.data = c.data ∧ d.cap = c.cap ∧ d.index = c.index ∧ d.bytes = c.bytes) :
    Gone p H I first k d ys old v (cost + extra) u :=
  t.imp fun _ t => ⟨t.1, h.along t.2.1 t.2.2 script⟩

/-- The next opcode of the script. -/
theorem Gone.next (h : Gone p H I first k c xs old v cost u) (some' : 0 < xs.length)
    (few : xs.length ≤ 1000) (bound : c.bytes.length ≤ 10000) (more : c.pos < c.bytes.length)
    (valid : Spend.Parses (c.bytes.drop c.pos)) :
    CheckedArrives p u
      (Here p H I first k { c with ordinal := c.ordinal + 1 } xs old v cost) := by
  obtain ⟨J, passed, s⟩ := h
  exact arrives_mono (Went.next ⟨J, passed, s.on, .refl⟩ some' few bound more valid)
    fun u ⟨K, ready, on, trail⟩ => ⟨K, ready, by simpa using s.along on trail ⟨rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.PayToHash
