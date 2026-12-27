import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.ScriptHashEnter
import BtcLean.Impl.ISA.X86.ScriptHashLoadedMemory
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagCaller

/-!
  # The call of VerifyScript in the concrete memory

  The unlocking script is at 0x2000, the locking script at 0x3000, the
  checker at 0x4800 and the witness at 0x4900. The status word lies above
  the return address, so that one range has all that the call may change.

  Checked claims:
  * The registers and the memory are those of a call to VerifyScript.
  * Both scripts, the witness and the static values are in use, can be read
    and are not in the range that the call changes.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Session)
open Verify.SequencePool (permissions imageIndex)
open Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {f : Flags} {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {a : Word}
  {n k : Nat}

/-- The registers of the caller. R9 names the status word. -/
def registers (flags : Script.Flags) (i : Nat) : Word :=
  if i = 9 then 0x28100 else flagRegisters flags i

/-- The state at the entry of VerifyScript. -/
def start (flags : Script.Flags) (f : Flags) (m : Memory) (sig pk : List UInt8)
    (items : List (List UInt8)) : State :=
  ⟨verifyEntry, registers flags, f, memory m items.isEmpty sig pk, 0x6000⟩

/-- The arguments of the call. -/
def call (flags : Script.Flags) (sig pk : List UInt8) (items : List (List UInt8)) :
    VerifyCall where
  sp := 0x27d10
  g := registers flags
  back := 0x5000
  guard := 0xc0ffee
  sig := 0x2000
  sigData := Core.LongUnlock.src
  sigCode := sig
  lock := 0x3000
  lockData := 0x10000
  lockCode := pk
  witness := 0x4900
  items := items
  flags := Eval.Consensus.argument flags
  checker := 0x4800
  err := 0x28100

/-- The range of the function starts at the bottom of the stack. -/
theorem range_stack : (call flags sig pk items).range = (stack.1 + 0#64, 69328) := by
  change ((0x27d10 : Word) - BitVec.ofNat 64 68560, 68560 + 768) = _
  decide

/-- The call changes only its stack and the status word. -/
theorem ranges_stack : ∀ r ∈ (call flags sig pk items).ranges, Part r stack := by
  simp only [VerifyCall.ranges, List.forall_mem_cons]
  refine ⟨?_, ?_, by simp⟩
  · rw [range_stack]
    exact .at_ _ _ (by decide)
  · rw [show ((call flags sig pk items).err, 4) = (stack.1 + 0x10fc0#64, 4) by
      change ((0x28100 : Word), 4) = _
      decide]
    exact .at_ _ _ (by decide)

/-- Objects below or above the stack are clear of them. -/
theorem ranges_apart (side : a.toNat + n ≤ 0x17140 ∨ 0x28104 ≤ a.toNat)
    (fit : a.toNat + n ≤ 2 ^ 64) : ∀ r ∈ (call flags sig pk items).ranges, Apart r (a, n) :=
  fun r mem => (apart side fit).mono (ranges_stack r mem)

/-- The unlocking script. -/
theorem unlocking (held : Reserved H (memory m empty sig pk)) (short : sig.length ≤ 1048576) :
    ScriptInput permissions H (memory m empty sig pk) (call flags sig pk items).ranges
      0x2000 Core.LongUnlock.src sig 1048576 := by
  have at_ : Core.LongUnlock.src.toNat = 0x3500000 := rfl
  obtain ⟨object, bytes⟩ := Core.LongUnlock.script
    (Verify.SequencePool.KeyHash.flagMemory m empty [] pk) short
  exact {
    script := ⟨object, Verify.SequencePool.readable (by decide),
      Verify.SequencePool.readable (by omega), ShaReply.reads rfl (by omega) bytes.contents,
      short⟩
    objectOwned := held.owned (by decide)
    owned := held.owned (by omega)
    objectClear := ranges_apart (.inl (by decide)) (by decide)
    clear := ranges_apart (.inr (by omega)) (by omega) }

/-- The locking script. -/
theorem locking (held : Reserved H (memory m empty sig pk)) (small : pk.length ≤ 10000) :
    ScriptInput permissions H (memory m empty sig pk) (call flags sig pk items).ranges
      0x3000 0x10000 pk := by
  have at_ : (0x10000 : Word).toNat = 0x10000 := rfl
  have entry := Verify.SequencePool.KeyHash.flagMemory.entry (sig := []) m empty flags
    (by decide) small
  have object := Core.LongUnlock.storage (bytes := sig)
    (show Core.LongUnlock.Away 0x3000 32 by decide) entry.pkStorage
  have bytes := Core.LongUnlock.range (bytes := sig) ⟨by omega, by omega, by omega⟩
    entry.pkBytes
  exact {
    script := ⟨object, Verify.SequencePool.readable (by decide),
      Verify.SequencePool.readable (by omega), ShaReply.reads rfl (by omega) bytes.contents,
      small⟩
    objectOwned := held.owned (by decide)
    owned := held.owned (by omega)
    objectClear := ranges_apart (.inl (by decide)) (by decide)
    clear := ranges_apart (.inl (by omega)) (by omega) }

/-- What stays fixed during the call. -/
theorem fixed (cover : lib.Covers (heapLibrary H))
    (held : Reserved H (memory (carried m) items.isEmpty sig pk)) (short : sig.length ≤ 1048576)
    (small : pk.length ≤ 10000) :
    VerifyFixed permissions H lib stack (memory (carried m) items.isEmpty sig pk)
      (memory (carried m) items.isEmpty sig pk) 0x6000 (call flags sig pk items) where
  ses := {
    cover := cover
    linked := helper small
    read := Verify.SequencePool.readable (by decide)
    write := Verify.SequencePool.writable (by decide) (by decide)
    tls := Verify.SequencePool.readable (by decide)
    guard := held.owned (by decide)
    away := apart (.inl (by decide)) (by decide) }
  linked := interpreter small
  frame := ⟨(by decide : (0x27d10 : Word).toNat % 16 = 0), ranges_stack (flags := flags)
    (sig := sig) (pk := pk) (items := items) _ List.mem_cons_self⟩
  guard := field (j := 6) small rfl (by decide)
  user := (by decide : (0x5000 : Word).toNat < 2 ^ 47)
  errInside := ranges_stack (flags := flags) (sig := sig) (pk := pk) (items := items) _
    (by simp [VerifyCall.ranges, call])
  errApart := by
    rw [range_stack]
    exact .of_reads (RV64.EngineWitness.separate (b := 0x28100) (k := 4) (by decide) (by decide)
      (by decide))
  errSome := (by decide : (0x28100 : Word) ≠ 0)
  sig := unlocking held short
  lock := locking held small
  witnessSome := (by decide : (0x4900 : Word) ≠ 0)
  witnessRead := Verify.SequencePool.readable (a := 0x4900) (by decide)
  witnessOwned := held.owned (a := 0x4900) (by decide)
  witnessClear := ranges_apart (a := 0x4900) (.inl (by decide)) (by decide)
  witnessEmpty := by
    have same := (Verify.SequencePool.KeyHash.flagMemory.cursors (carried m) items.isEmpty []
      small).2
    rw [Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff] at same
    have last := Core.LongUnlock.frame (bytes := sig) (m := Verify.SequencePool.KeyHash.flagMemory
      (carried m) items.isEmpty [] pk) (show Core.LongUnlock.Away (0x4900 + 8) 8 by decide)
    have first := Core.LongUnlock.frame (bytes := sig) (m := Verify.SequencePool.KeyHash.flagMemory
      (carried m) items.isEmpty [] pk) (show Core.LongUnlock.Away 0x4900 8 by decide)
    rw [← last, ← first] at same
    exact same
  static := firstByte (field (j := imageIndex witnessGuard) small rfl (by decide))
  staticRead := Verify.SequencePool.readable (by decide)
  staticClear := ranges_apart (.inr (by decide)) (by decide)

/-- The state is one at the entry. -/
theorem entry (held : Reserved H (memory m items.isEmpty sig pk))
    (room : H.room (memory m items.isEmpty sig pk) k) (small : pk.length ≤ 10000) :
    VerifyEntry permissions H stack (memory m items.isEmpty sig pk) 0x6000
      (call flags sig pk items) [] k (start flags f m sig pk items) where
  pc := rfl
  top := (by decide : (0x28008 : Word) = 0x27d10 + 760#64)
  tls := rfl
  direction := (by decide : (0x29040 : Word).getLsbD 0 = false)
  saved _ _ := rfl
  link := field (a := 0x28008) (j := 9) small rfl (by decide)
  sigArg := rfl
  lockArg := rfl
  witnessArg := rfl
  flagsArg := Eval.Consensus.move flags
  checkerArg := rfl
  errArg := rfl
  work := .start (held.owned (by decide)) room

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
