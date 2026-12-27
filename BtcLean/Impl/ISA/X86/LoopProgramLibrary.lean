import BtcLean.Impl.ISA.X86.LoopLibrary
import BtcLean.Impl.ISA.X86.LoopProgramCalls
import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.WireCalls

/-!
  # The library also serves witness programs on x86-64

  For a witness program btcd calls more functions of the runtime. They build the P2PKH
  script of a P2WPKH output, and they write to the digest of the BIP143 signature hash.

  Checked claims:
  * The library that meets all contracts of the loop also meets these contracts.
  * The wire writers append the exact serialization to the digest.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ProgramCalls)
open BtcLean.Serialize

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s : State} {d depth top fee n : Nat} {base a b c : Word} {code : Array (BitVec 8)}
  {result : State → Prop}

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

/-- A reply of the model. -/
private theorem reply {t : State} (eq : loopReply A s = some t) (h : result t) :
    Answers (loopLibrary A) s result := Library.over_own eq h

private theorem makes (u : Usable p A) : ArrayRoutine p (loopLibrary A) A.heap
    (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type) 3 depth := by
  intro I start s e type _ room
  obtain ⟨lined, read, write, free, live, zero, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 3) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 8)]) u.1 u.2 room
    fun _ => 0
  refine reply (t := ret s (A.top s.mem) 0 0 (A.take s.mem 3 fun _ => 0)) ?_
    ⟨back e, fun _ => lined, read, write, free, live, zero, effect⟩
  unfold loopReply programReply
  rw [e.run.pc, type]
  rfl

private theorem bytes (u : Usable p A) : KeyHash.GrowsHeader p (loopLibrary A) A.heap depth := by
  intro I start s e _ cap _ type _ _ room
  obtain ⟨-, read, write, free, live, same, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 24) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)]) u.1 u.2 room
    fun i => s.mem (s.regs 0 + word i)
  refine reply (t := ret s (A.top s.mem) 23 24
    (A.take s.mem 24 fun i => s.mem (s.regs 0 + word i))) ?_
    ⟨back e, rfl, rfl, ⟨read, write, free, live⟩, fun i lt => same i (by omega), effect⟩
  unfold loopReply programReply
  rw [e.run.pc, type, cap]
  rfl

private theorem buffers : KeyHash.GrowsBuffer p (loopLibrary A) A.heap depth := by
  intro I start s off e _ _ _ _ dst _ _ _ _
  have moved := LegacyBuffer.move_frame s.mem (s.regs 4 + word off) (s.regs 0) 23
  refine reply (t := ret s (s.regs 8) 25 32 (LegacyBuffer.move s.mem (s.regs 8) (s.regs 0) 23)) ?_
    ⟨back e, dst, rfl, rfl, fun i lt => ?_, ?_⟩
  · unfold loopReply programReply
    rw [e.run.pc]
    rfl
  · change LegacyBuffer.move s.mem (s.regs 8) (s.regs 0) 23 _ = _
    rw [dst]
    exact LegacyBuffer.move_byte i lt
  change GoEffect p writerAssert A.heap (s.regs 4) _ 0 s.mem
    (LegacyBuffer.move s.mem (s.regs 8) (s.regs 0) 23)
  rw [dst]
  refine (GoEffect.changes (rs := [(s.regs 4 + word off, 23)]) (.framed moved (.head _))
    fun x mine r one => ?_).mono fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    exact e.frame.held.off_high (e.frame.held.records x mine) (by dsimp only; omega)
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

private theorem copies (u : Usable p A) :
    KeyHash.MovesSlice p (loopLibrary A) A.heap depth := by
  intro I start s off e _ src _ _ _ room
  obtain ⟨-, read, write, free, live, same, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 32) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 32)]) u.1 u.2 room
    fun i => s.mem (s.regs 3 + word i)
  refine reply (t := ret s (A.top s.mem) 25 32
    (A.take s.mem 32 fun i => s.mem (s.regs 3 + word i))) ?_
    ⟨back e, rfl, rfl, ⟨read, write, free, live⟩, fun i lt => ?_, effect⟩
  · unfold loopReply programReply
    rw [e.run.pc]
    rfl
  exact (same i (by omega)).trans (by rw [src])

/-- The library meets the contracts of verifyWitnessProgram. -/
theorem program_services (u : Usable p A) (d : Nat) : ProgramCalls p (loopLibrary A) A.heap d where
  makes := makes u
  bytes := bytes u
  buffers := buffers
  copies := copies u
  moves := ((loop_services u d).signing (fun _ => False) fun _ => 0).copies
  scripts := redeem_services u d

/-- Bytes that go to a digest change only the digest. -/
private theorem sink {msg input : List UInt8}
    (own : GoSink p A.heap ⟨s.regs 4, depth, top⟩ I (s.regs 3) msg s.mem)
    (fits : msg.length + input.length < 2 ^ 64) (rs : List (Word × Nat)) :
    ShaStream.At (ShaStream.extend s.mem (s.regs 3) input) (s.regs 3) (msg ++ input) ∧
      GoEffect p writerAssert A.heap (s.regs 4) ((s.regs 3, 120) :: rs) fee s.mem
        (ShaStream.extend s.mem (s.regs 3) input) :=
  ⟨own.stream.extend fits, (own.toGoOwned.own (.head _)
    (.framed (ShaStream.extend_frame _ _ _) (.head _))).weaken (Nat.zero_le _)⟩

/-- The length prefix of a script takes at most nine bytes. -/
theorem code_length (input : List UInt8) :
    (Script.Sighash.serializeScriptCode input).length ≤ input.length + 9 := by
  unfold Script.Sighash.serializeScriptCode
  rw [List.length_append, Nat.add_comm]
  exact Nat.add_le_add_left (CompactSize.encode_length_le _) _

/-- The two wire writers append the serialization to the digest. -/
theorem wire_services : WireCalls p (loopLibrary A) A.heap depth fee where
  script I start msg input s e table own fits _ _ _ _ _ actual _ := by
    have few := code_length input
    have done := sink (fee := fee) own (input := Script.Sighash.serializeScriptCode input)
      (by omega) [(s.regs 4 + 8, 48)]
    refine reply (t := ret s 0 0 0 (ShaStream.extend s.mem (s.regs 3)
      (Script.Sighash.serializeScriptCode input))) ?_ ⟨back e, rfl, done.1, done.2⟩
    unfold loopReply programReply
    rw [e.run.pc, actual, ite_eq_left (c := _ ∧ ToDigest s) ⟨rfl, table.2⟩]
    rfl
  output I start msg s e table own fits _ _ _ _ _ _ _ _ := by
    have few : (Codec.encode (Spend.TxRead.output s.mem (s.regs 6))).length ≤
        (Spend.TxRead.slice s.mem (s.regs 6 + 8)).length + 17 := by
      have := code_length (Spend.TxRead.slice s.mem (s.regs 6 + 8))
      have eq := Script.Sighash.serializeScriptCode_eq_encode
        (Spend.TxRead.script s.mem (s.regs 6 + 8))
      change Script.Sighash.serializeScriptCode (Spend.TxRead.slice s.mem (s.regs 6 + 8)) = _ at eq
      change (Codec.encode (UInt64.ofBitVec _) ++ Codec.encode
        (Spend.TxRead.script s.mem (s.regs 6 + 8))).length ≤ _
      rw [List.length_append, ← eq]
      have eight : (Codec.encode (UInt64.ofBitVec (readLE s.mem (s.regs 6) 8))).length = 8 :=
        encodeBitVecLE_length 8 _
      omega
    have done := sink (fee := fee) own
      (input := Codec.encode (Spend.TxRead.output s.mem (s.regs 6)))
      (by omega) [(s.regs 4 + 8, 32)]
    refine reply (t := ret s 0 0 0 (ShaStream.extend s.mem (s.regs 3)
      (Codec.encode (Spend.TxRead.output s.mem (s.regs 6))))) ?_ ⟨back e, rfl, done.1, done.2⟩
    unfold loopReply programReply
    rw [e.run.pc, ite_eq_left (c := _ ∧ ToDigest s) ⟨rfl, table.2⟩]
    rfl

end BtcLean.Impl.ISA.X86.Services
