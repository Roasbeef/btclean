import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.MultisigSceneCall
import BtcLean.Impl.ISA.X86.ModelKey

/-!
  # The example memory at a call of opcodeCheckMultiSig on x86-64

  The memory has the linked images, a transaction, the script, the engine with
  its main stack, the operands and the return address of the call. The bump
  allocator has given away all of that heap.

  Checked claims:
  * Every address of the example that the opcode may read keeps its value.
  * The stack area of the call is free, and the runtime knows it.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Seen)
open BtcLean.Impl.ISA.Multisig.Scene (scene Laid)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

/-- The stack pointer at the call. -/
def desk : Word := 0x7cfffffffed0

/-- The number of words that the engine and the operands take. -/
def taken : Nat := 0x1a22000

/-- The memory at the call. -/
def called (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) (c : Call)
    (cur : Cursor) (flags : Script.Flags) : Memory :=
  arena.settle (storeLE 8
    (scene (start body i input sig pk) 0x2000 c cur flags i pk.length) desk c.back) taken

/-- The inputs of the opcode: the stack bound of the goroutine, and everything below the free part
of the arena except for the records and the two words of the engine that the opcode writes. -/
def given (x : Word) : Prop :=
  (x.toNat < 0x11110000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∧
    ¬arena.Record x ∧ ¬(0x11000128 ≤ x.toNat ∧ x.toNat < 0x11000130) ∧
    ¬(0x11000178 ≤ x.toNat ∧ x.toNat < 0x11000180)

variable {body : TxBody} {i depth n off : Nat} {input : TxIn} {sig pk : List UInt8} {c : Call}
  {cur : Cursor} {flags : Script.Flags} {a x : Word} {m : Memory}

/-- The memory below the stack is that of the scene. -/
theorem called_low (low : x.toNat < 0x7a0000000000) (free : ¬arena.Record x) :
    called body i input sig pk c cur flags x =
      scene (start body i input sig pk) 0x2000 c cur flags i pk.length x := by
  unfold called
  rw [GoBump.settle_off free, storeLE, ite_eq_right]
  rw [BitVec.toNat_sub, show desk.toNat = 0x7cfffffffed0 from rfl]
  omega

/-- A read of such bytes. -/
theorem called_read (span : Span (fun x => x.toNat < 0x11110000 ∧ ¬arena.Record x) a n) :
    readLE (called body i input sig pk c cur flags) a n =
      readLE (scene (start body i input sig pk) 0x2000 c cur flags i pk.length) a n :=
  Spend.TxRead.Spans.keep (fun _ h => called_low (Nat.lt_trans h.1 (by decide)) h.2) span

/-- The first memory of the example is still there. -/
theorem called_same (h : Lasting live old x) :
    called body i input sig pk c cur flags x = start body i input sig pk x := by
  obtain ⟨low, free⟩ := lasting_low h
  rw [called_low (by omega) free, Multisig.Scene.scene_low (by omega)]

/-- The return address lies at the stack pointer. -/
theorem called_back : readLE (called body i input sig pk c cur flags) desk 8 = c.back := by
  refine (Spend.TxRead.Spans.keep (P := fun x => 0x7cfffffffed0 ≤ x.toNat)
    (fun x high => GoBump.settle_off fun mine => ?_)
      (interval (a := desk) (by decide) fun x lo _ => lo)).trans (Btcd.RiscV.readLE_store64 _ _ _)
  have := records mine
  omega

/-- The words in use. -/
theorem called_used : arena.used (called body i input sig pk c cur flags) = taken := by
  rw [GoBump.used, called, (arena.settle_read _ _).1]
  decide

/-- The caches of the type assertions are valid. -/
theorem called_cached :
    writerAssert.Cached permissions arena.heap (called body i input sig pk c cur flags) :=
  (arena.settled usable.1).1

/-- The inputs of the example are inputs of the opcode. -/
theorem given_lasting (h : Lasting live old x) : given x := by
  obtain ⟨low, free⟩ := lasting_low h
  exact ⟨by omega, free, by omega, by omega⟩

/-- A range above the images is an input unless it touches one of the two
words. -/
theorem given_high (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x11110000)
    (one : a.toNat + n ≤ 0x11000128 ∨ 0x11000130 ≤ a.toNat)
    (two : a.toNat + n ≤ 0x11000178 ∨ 0x11000180 ≤ a.toNat) : Span (Seen permissions given) a n :=
  interval (by omega) fun x lo hi =>
    ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, by omega, fun mine => by
      have := records mine
      omega, by omega, by omega⟩

/-- What the runtime leaves alone at the call. -/
theorem called_safe (used : arena.used m = taken) (free : ¬arena.Record x)
    (place : x.toNat < 0x11110000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000 ∨
      desk.toNat ≤ x.toNat) : arena.heap.Safe desk m x := by
  have at_ : desk.toNat = 0x7cfffffffed0 := rfl
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    rw [used, show taken = 0x1a22000 from rfl]
    omega
  change x.toNat < 0x7a0000000000 ∨ _
  omega

/-- An address outside the stack area. -/
theorem desk_off (small : depth ≤ 2 ^ 40) (low : x.toNat < 0x7a0000000000) :
    (⟨desk, depth, 48⟩ : StackArea).Off x := by
  have base : (desk - word depth).toNat = 0x7cfffffffed0 - depth := by
    rw [BitVec.toNat_sub, show desk.toNat = 0x7cfffffffed0 from rfl, word, BitVec.toNat_ofNat]
    omega
  change depth + 48 ≤ (x - (desk - word depth)).toNat
  rw [BitVec.toNat_sub, base]
  omega

/-- The stack area of the call, with the inputs of any of the two memories. -/
theorem desk_frame {I : Word → Prop} {first : Memory} (used : arena.used m = taken)
    (small : depth ≤ 2 ^ 40) (sub : ∀ x, I x → given x) (same : ∀ x, I x → m x = first x)
    (guard : Span I (thread + 16) 8) (bound : readLE first (thread + 16) 8 = stackLimit) :
    GoFrame permissions arena.heap ⟨desk, depth, 48⟩ thread I first m where
  held := area_held small
  aligned := (by decide : desk.toNat % 8 = 0)
  used := by
    have at_ : desk.toNat = 0x7cfffffffed0 := rfl
    refine ⟨interval (show desk.toNat + 48 ≤ 2 ^ 64 by decide) fun x lo hi =>
      called_safe used (fun mine => ?_) (.inr (.inr lo)),
      fun x lo _ => .inr ?_⟩
    · have := records mine
      dsimp only at lo
      omega
    change 0x7a0000000000 ≤ x.toNat at lo
    change 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, guard_read.mono fun _ h => h.2, guard⟩
  bound := by
    rw [bound]
    change 0x7a0000001000 + depth ≤ 0x7cfffffffed0
    omega
  mark _ := by
    rw [bound]
    exact guard_mark
  off x mem := desk_off small (by have := (sub x mem).1; omega)
  same := same
  safe x mem := called_safe used (sub x mem).2.1 (by have := (sub x mem).1; omega)

/-- A word of the engine that the opcode may write. -/
theorem desk_owned (used : arena.used m = taken) (small : depth ≤ 2 ^ 40)
    (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x11110000)
    (free : ∀ x, given x → n ≤ (x - a).toNat) :
    GoOwned permissions arena.heap ⟨desk, depth, 48⟩ given a n m where
  read := interval (by omega) fun x lo up =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega
  write := interval (by omega) fun x down up =>
    ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  safe := interval (by omega) fun x down up => called_safe used (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => desk_off small (by omega)
  apart := free

end BtcLean.Impl.ISA.X86.Model
