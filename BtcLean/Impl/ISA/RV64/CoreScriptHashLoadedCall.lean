import BtcLean.Impl.ISA.Core.LongUnlock
import BtcLean.Impl.ISA.RV64.CoreScriptHashEnter
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedMemory

/-!
  # The concrete call of VerifyScript on RV64

  The caller passes both scripts, the witness vector, the flags, the
  checker and the status pointer in the registers of the calling
  convention. The status word is a local variable of the caller.

  Checked claims:
  * The state is one at the entry of VerifyScript.
  * The conditions of the P2SH theorems on the scripts, the witness, the
    stack and Core's constants hold.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (StaticWord thirdAt third spanAt spanThird mostAt most)
open CoreSpend (Data Session StackFrame heapLibrary guardSlot)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {a v : Word}
  {code : Array (BitVec 8)} {n j k : Nat}

/-- The registers of the caller. A5 names the status word. -/
def registers (flags : Script.Flags) : Nat → Word
  | 1 => 0x5000
  | 2 | 15 => 0x282d0
  | 10 => 0x2000
  | 11 => 0x3000
  | 12 => 0x4900
  | 13 => X86.Eval.Consensus.argument flags
  | 14 => 0x4800
  | i => BitVec.ofNat 64 (0x9010 + i)

/-- The state at the entry of VerifyScript. -/
def start (flags : Script.Flags) (m : Memory) (sig pk : List UInt8) (items : List (List UInt8)) :
    State :=
  ⟨verifyEntry, registers flags, memory m items.isEmpty sig pk⟩

/-- The arguments of the call. -/
def call (flags : Script.Flags) (sig pk : List UInt8) (items : List (List UInt8)) :
    VerifyCall where
  sp := 0x28000
  g := registers flags
  back := 0x5000
  cell := 0x6028
  guard := 0xc0ffee
  sig := 0x2000
  sigData := Core.LongUnlock.src
  sigCode := sig
  lock := 0x3000
  lockData := 0x10000
  lockCode := pk
  witness := 0x4900
  items := items
  flags := X86.Eval.Consensus.argument flags
  checker := 0x4800
  err := 0x282d0

/-- The range of the function starts at the bottom of the stack. -/
theorem range_stack : (call flags sig pk items).range = (stack.1 + 0#64, 69216) := by
  change ((0x28000 : Word) - BitVec.ofNat 64 68496, 68496 + 720) = _
  decide

/-- The call changes only its stack and the status word. -/
theorem ranges_stack : ∀ r ∈ (call flags sig pk items).ranges, Part r stack := by
  simp only [VerifyCall.ranges, List.forall_mem_cons]
  refine ⟨?_, ?_, by simp⟩
  · rw [range_stack]
    exact .at_ _ _ (by decide)
  · rw [show ((call flags sig pk items).err, 4) = (stack.1 + 0x10e60#64, 4) by
      change ((0x282d0 : Word), 4) = _
      decide]
    exact .at_ _ _ (by decide)

/-- Objects below or above the stack are clear of them. -/
theorem ranges_apart (side : a.toNat + n ≤ 0x17470 ∨ 0x282d4 ≤ a.toNat)
    (fit : a.toNat + n ≤ 2 ^ 64) : ∀ r ∈ (call flags sig pk items).ranges, Apart r (a, n) :=
  fun r mem => (apart side fit).mono (ranges_stack r mem)

/-- The unlocking script. -/
theorem unlocking (held : Reserved H (memory m empty sig pk)) (short : sig.length ≤ 1048576) :
    ScriptInput permissions H (memory m empty sig pk) (call flags sig pk items).ranges
      0x2000 Core.LongUnlock.src sig 1048576 := by
  have at_ : Core.LongUnlock.src.toNat = 0x3500000 := rfl
  obtain ⟨object, bytes⟩ := Core.LongUnlock.script
    (Core.Legacy.Loader.memory m (parts empty pk) []) short
  exact {
    script := ⟨object, by decide, readable (by decide),
      interval (by omega) fun x lo hi => .inr (.inl (by omega)),
      ShaReply.reads rfl (by omega) bytes.contents, short⟩
    objectOwned := held.owned (by decide)
    owned := held.owned (by omega)
    objectClear := ranges_apart (.inl (by decide)) (by decide)
    clear := ranges_apart (.inr (by omega)) (by omega) }

/-- The locking script. -/
theorem locking (held : Reserved H (memory m empty sig pk)) (small : pk.length ≤ 10000) :
    ScriptInput permissions H (memory m empty sig pk) (call flags sig pk items).ranges
      0x3000 0x10000 pk := by
  have at_ : (0x10000 : Word).toNat = 0x10000 := rfl
  have bytes := Core.LongUnlock.range (bytes := sig) ⟨by omega, by omega, by omega⟩
    (Core.Legacy.Loader.locking (fallback := m) (sig := []) (ordered (empty := empty) small) small
      (i := 6) rfl)
  exact {
    script := ⟨.inr ⟨(Core.LongUnlock.frame (by decide)).trans (Core.Legacy.Loader.readSize (i := 1)
        (ordered small) rfl (by omega) (Core.SplitScript.apart (by decide))),
      field (j := 0) small rfl (by decide)⟩, by decide, readable (by decide), readable (by omega),
      ShaReply.reads rfl (by omega) bytes.contents, small⟩
    objectOwned := held.owned (by decide)
    owned := held.owned (by omega)
    objectClear := ranges_apart (.inl (by decide)) (by decide)
    clear := ranges_apart (.inl (by omega)) (by omega) }

/-- A linked constant. -/
theorem static (held : Reserved H (memory m empty sig pk)) (small : pk.length ≤ 10000)
    (listed : (parts empty pk)[j]? = some (.image a code))
    (place : 0x282d4 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x1000000) (even : a.toNat % n = 0)
    (size : n ≤ code.size) (value : readLE (fun x => code[x.toNat]!) 0 n = v) (few : n ≤ 8) :
    StaticWord permissions H stack (memory m empty sig pk) a n v :=
  ⟨constant small listed (by omega) size value few, access even (by omega) (by omega),
      held.owned (by omega),
    apart (.inr place.1) (by omega)⟩

/-- What stays fixed during the call. -/
theorem fixed (cover : lib.Covers (heapLibrary H))
    (held : Reserved H (memory m items.isEmpty sig pk)) (short : sig.length ≤ 1048576)
    (small : pk.length ≤ 10000) :
    VerifyFixed permissions H lib stack (memory m items.isEmpty sig pk)
      (memory m items.isEmpty sig pk) (call flags sig pk items) where
  ses := {
    cover := cover
    linked := helper small
    read := readable (by decide)
    write := interval (by decide) fun _ lo hi => .inl ⟨lo, hi⟩
    slotRead := access (by decide) (by decide)
    slotValue := field (j := imageIndex guardSlot) small rfl (by decide)
    slotOwned := held.owned (by decide)
    slotAway := apart (.inr (by decide)) (by decide)
    tls := access (a := 0x6028) (by decide) (by decide)
    guard := held.owned (a := 0x6028) (by decide)
    away := apart (a := 0x6028) (.inl (by decide)) (by decide)
    last := by
      change ¬((0 < (18446744073709551615#64).toNat ∧ _) ∨ _)
      decide }
  linked := interpreter small
  frame := ⟨(by decide : (0x28000 : Word).toNat % 16 = 0), ranges_stack (flags := flags)
    (sig := sig) (pk := pk) (items := items) _ List.mem_cons_self⟩
  guard := field (a := 0x6028) (j := 5) small rfl (by decide)
  even := (by decide : (0x5000 : Word).toNat % 2 = 0)
  errInside := ranges_stack (flags := flags) (sig := sig) (pk := pk) (items := items) _
    (by simp [VerifyCall.ranges, call])
  errApart := by
    rw [range_stack]
    exact .of_reads (separate (b := 0x282d0) (k := 4) (by decide) (by decide) (by decide))
  errSome := (by decide : (0x282d0 : Word) ≠ 0)
  errEven := (by decide : (0x282d0 : Word).toNat % 4 = 0)
  sig := unlocking held short
  lock := locking held small
  witnessSome := (by decide : (0x4900 : Word) ≠ 0)
  witnessEven := (by decide : (0x4900 : Word).toNat % 8 = 0)
  witnessRead := readable (a := 0x4900) (by decide)
  witnessOwned := held.owned (a := 0x4900) (by decide)
  witnessClear := ranges_apart (a := 0x4900) (.inl (by decide)) (by decide)
  witnessEmpty := by
    have first : readLE (memory m items.isEmpty sig pk) 0x4900 8 = 0x4a00 :=
      field (j := 3) small rfl (by decide)
    have last : readLE (memory m items.isEmpty sig pk) (0x4900 + 8#64) 8 = _ :=
      field (a := 0x4908) (j := 4) small rfl (by decide)
    change readLE _ (0x4900 + 8#64) 8 = readLE _ 0x4900 8 ↔ items = []
    rw [first, last]
    cases items <;> simp
  static := constant (j := imageIndex coreRV64WitnessGuard) small rfl (by decide) (by decide)
    (by decide) (by decide)
  staticRead := readable (by decide)
  staticClear := ranges_apart (.inr (by decide)) (by decide)
  third := static (j := imageIndex coreRV64InverseThreeBase) held small rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)
  span := static (j := imageIndex coreRV64VectorOverflowBase) held small rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)
  most := static (j := imageIndex coreRV64VectorMaxBase) held small rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The state is one at the entry. -/
theorem entry (held : Reserved H (memory m items.isEmpty sig pk))
    (room : H.room (memory m items.isEmpty sig pk) k) :
    VerifyEntry permissions H stack (memory m items.isEmpty sig pk) (call flags sig pk items) [] k
      (start flags m sig pk items) where
  pc := rfl
  link := rfl
  top := (by decide : (0x282d0 : Word) = 0x28000 + 720#64)
  saved _ _ := rfl
  sigArg := rfl
  lockArg := rfl
  witnessArg := rfl
  flagsArg := rfl
  checkerArg := rfl
  errArg := rfl
  work := .start (held.owned (by decide)) room

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
