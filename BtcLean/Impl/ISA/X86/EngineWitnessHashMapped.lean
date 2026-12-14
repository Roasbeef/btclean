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

/-- The same reached state provides both the checked call and the
executable opcodeHash160 body. -/
def MappedRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ v, HashRunAt (HashLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key v ∧
    Loaded live old v.mem btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)

/-- The actual constructor, OP_DUP and next Step run on the extended
layout and reach opcodeHash160 with its full executable image. -/
theorem mapped (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    MappedRun i count sig h signature key := by
  let pk := Script.payToPubKeyHashScript h
  have enc : pk = 118 :: 169 :: 20 :: (h ++ [136, 172]) := keyHashEncoding size
  let r := Split.regs i pk
  let m := HashLayout.memory i count sig pk
  have sigSmall := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSize : pk.length = 25 := keyHashLength size
  have pkSmall : pk.length ≤ 10000 := by omega
  have ok := HashLayout.ordered valid fit sigSmall pkSmall
  have prior := DupLayout.ordered valid fit sigSmall pkSmall
  let e := HashLayout.entry valid fit sigSmall pkSmall
  have env := HashLayout.setup ok
  have image := HashLayout.parser ok
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses sigSmall
  have parsed : Parses pk := keyHashParses size
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) parsed pkSmall
  have pos : 0 < sig.length :=
    List.length_pos_of_ne_nil fun nil => absurd (unlock.nil_iff.mp nil) (by simp)
  have link : readLE m (r 4) 8 = 0x5000 := Segment.readField (i := 7) ok rfl
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := Segment.readField (i := 6) ok rfl
  have off (bit : Nat) : (((r 8).truncate 32).zeroExtend 64).getLsbD bit = false := by
    rw [show r 8 = 0 from rfl]
    simp
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := sig) (r := r) (fs := 0) (f := .unknown) env e
      (.inl (nonzeroScript pos sigSmall)) (off 5) (off 10) (.inl (off 0)) rfl rfl rfl
      first.access.guard (by rw [guard]; decide) objects Split.clearAt Push.free image
      first second rfl sigSmall pkSmall (HashLayout.stackSetup ok) stackAllocations (off 8) (off 12)
      transaction (by rw [link]; decide)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have second' : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (118 :: 169 :: 20 :: (h ++ [136, 172])) := by
    rw [← enc]
    exact second
  obtain ⟨u, via, _, _, _, w, path, next, original, top, copy, _⟩ :=
    executePairDup (ra := 0x5000) (pk := 169 :: 20 :: (h ++ [136, 172]))
      ret env
      (HashLayout.executeCode ok) image first second' (HashLayout.dispatchCode ok)
      (HashLayout.reload ok 26 rfl (DupLayout.helper prior)) Dup.frame
      (by rw [guard]; decide) rfl stackClear apart
      (Split.callsAt _ _ _ _ _ ret).1 (HashLayout.dropCode ok)
      ⟨dropLive, priorSpan (by decide), priorSpan (by decide)⟩ (priorSpan (by decide))
      (conversion _) (off 5) pos sigSmall unlock (by simp) (by rw [← enc]; rfl)
      (enc ▸ pkSmall) (enc ▸ parsed)
  have cap : (r 1).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [pkSize]
    decide
  have raw : e.cap.toNat = sig.length := by
    change (word sig.length).toNat = sig.length
    simp [word]
    omega
  rw [← enc, cap] at next
  rw [raw] at original top copy
  rw [pkSize] at second
  obtain ⟨v, run⟩ := toHash (h := h) ret via path next original top copy env
    (HashLayout.executeCode ok) image first second (HashLayout.dispatchCode ok) sigSmall size
  exact ⟨v, run, run.handler (HashLayout.handler ok)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
