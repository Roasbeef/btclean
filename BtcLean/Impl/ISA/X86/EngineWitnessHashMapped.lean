import BtcLean.Impl.ISA.X86.EngineWitnessFixedRead
import BtcLean.Impl.ISA.Spend.TxInstalled
import BtcLean.Impl.ISA.X86.EngineWitnessHashLayout

/-!
  # The x86-64 P2PKH call with its executable handler

  The new segment is present before the constructor runs. The
  script switch, both locking opcodes and the pushed link must
  leave the image intact up to the real helper entry.

  Checked claims:
  * All of opcodeHash160 remains mapped, executable and protected
    when the dispatcher calls it with three occupied stack slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live prior priorSpan window)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- The helper image in the caller's protected memory survives
through the checked hash call. -/
theorem HashRunAt.handler {m : Memory} {v : State}
    (run : HashRunAt m i sig h signature key v)
    (text : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)) :
    Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, call⟩, _⟩ := run
  exact text.after call.kept

/-- On the supplied caller memory the same state has both the checked
call and all executable bytes of opcodeHash160. -/
def MappedOn (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ v, HashRunAt m i sig h signature key v ∧
    Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)

/-- The same reached state provides both the checked call and the
executable opcodeHash160 body. -/
def MappedRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  MappedOn (HashLayout.memory i count sig (Script.payToPubKeyHashScript h)) i sig h signature key

/-- Every ordered layout supplying these images runs the same checked
constructor, unlocking pushes, duplication and hash dispatch. -/
theorem mappedOnIn {tail : List Segment} {m : Memory}
    (ok : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript h) tail))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (e : Spend.Entry (UserSpan permissions.readable) m old 0x2000 (word i) i count sig.length)
    (script : e.script = 0xc000) (room : e.cap = word sig.length)
    (env : Setup permissions live old m) (stackInfo : StackSetup permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (execute : Images permissions live old m) (dispatch : DispatchImages permissions live old m)
    (drop : DropImages permissions live old m)
    (dup : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan permissions.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (handler : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)) :
    ∃ v, HashRunAt m i sig h signature key v ∧
      Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
        (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size) ∧
      FromConstructor m i sig h v.mem := by
  let pk := Script.payToPubKeyHashScript h
  have enc : pk = 118 :: 169 :: 20 :: (h ++ [136, 172]) := keyHashEncoding size
  let r := Split.regs i pk
  have sigSmall := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSize : pk.length = 25 := keyHashLength size
  have pkSmall : pk.length ≤ 10000 := by omega
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses sigSmall
  have parsed : Parses pk := keyHashParses size
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) parsed pkSmall
  have pos : 0 < sig.length :=
    List.length_pos_of_ne_nil fun nil => absurd (unlock.nil_iff.mp nil) (by simp)
  have link : readLE m (r 4) 8 = 0x5000 := ok.readField (i := 7) rfl
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := ok.readField (i := 6) rfl
  have off (bit : Nat) : (((r 8).truncate 32).zeroExtend 64).getLsbD bit = false := by
    rw [show r 8 = 0 from rfl]
    simp
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := sig) (r := r) (fs := 0) (f := .unknown) env e
      (.inl (nonzeroScript pos sigSmall)) (off 5) (off 10) (.inl (off 0)) rfl rfl rfl
      first.access.guard (by rw [guard]; decide) objects Split.clearAt Push.free image
      (by rw [script, room]; exact first) second rfl sigSmall pkSmall stackInfo
      stackAllocations (off 8) (off 12)
      transaction (by rw [link]; decide)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  rw [script, room] at ret
  have second' : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (118 :: 169 :: 20 :: (h ++ [136, 172])) := by
    rw [← enc]
    exact second
  obtain ⟨u, via, _, _, fields, reset, _, w, path, next, original, top, copy, _, holds⟩ :=
    executePairDupHolding (ra := 0x5000) (pk := 169 :: 20 :: (h ++ [136, 172]))
      ret env execute image first second' dispatch dup Dup.frame
      (by rw [guard]; decide) rfl stackClear apart
      (Split.callsAt _ _ _ _ _ ret).1 drop
      ⟨dropLive, priorSpan (by decide), priorSpan (by decide)⟩ (priorSpan (by decide))
      (conversion _) (off 5) pos sigSmall unlock (by simp) (by rw [← enc]; rfl)
      (enc ▸ pkSmall) (enc ▸ parsed)
  have cap : (r 1).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [pkSize]
    decide
  have raw : (word sig.length).toNat = sig.length := by
    simp [word]
    omega
  rw [← enc, cap] at next
  rw [raw] at original top copy
  rw [pkSize] at second
  obtain ⟨v, run, hash⟩ := toHashFrom (h := h) ret via path next original top copy env
    execute image first second dispatch sigSmall size
  have locked : FromConstructor m i sig h u.mem := ⟨s, ret, fields, reset⟩
  have afterDup : FromConstructor m i sig h w.mem :=
    locked.after fun a n read => holds a n read.dup
  exact ⟨v, run, run.handler handler, afterDup.hash hash⟩

/-- Loading the listed segments over empty memory gives the same checked
entry to the mapped HASH160 handler. -/
theorem mappedOn {tail : List Segment} {m : Memory}
    (ok : Segment.ordered 0
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript h) tail) = true)
    (installed : m = Segment.load
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript h) tail))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (e : Spend.Entry (UserSpan permissions.readable) m old 0x2000 (word i) i count sig.length)
    (script : e.script = 0xc000) (room : e.cap = word sig.length)
    (env : Setup permissions live old m) (stackInfo : StackSetup permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (execute : Images permissions live old m) (dispatch : DispatchImages permissions live old m)
    (drop : DropImages permissions live old m)
    (dup : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan permissions.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (handler : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)) :
    MappedOn m i sig h signature key := by
  subst m
  obtain ⟨v, run, body, _⟩ := mappedOnIn (.stock ok) unlock size e script room env
    stackInfo image execute dispatch drop dup handler
  exact ⟨v, run, body⟩

/-- The actual constructor, OP_DUP and next Step run on the extended
layout and reach opcodeHash160 with its full executable image. -/
theorem mapped (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    MappedRun i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := HashLayout.ordered valid fit small pkSmall
  have prior := DupLayout.ordered valid fit small pkSmall
  exact mappedOn ok rfl unlock size (HashLayout.entry valid fit small pkSmall) rfl rfl
    (HashLayout.setup ok) (HashLayout.stackSetup ok) (HashLayout.parser ok)
    (HashLayout.executeCode ok) (HashLayout.dispatchCode ok) (HashLayout.dropCode ok)
    (HashLayout.reload ok 26 rfl (DupLayout.helper prior)) (HashLayout.handler ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
