import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.ProgramScriptRun
import BtcLean.Impl.ISA.RV64.SteadyCache

/-!
  # One library meets the contracts of a P2WPKH spend on RV64

  The theorems about btcd's P2WPKH path assume contracts for more library
  calls. The library of simple functions meets them too.

  Checked claims:
  * The library serves the calls of payToPubKeyHashScript.
  * It serves the wire writers of the BIP143 signature hash.
  * It keeps the cache of type assertions valid.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {m : Memory}
  {s : State} {depth fee : Nat} {d : Word} {msg input : List UInt8}

/-- A write to a digest changes only its 120 bytes. -/
private theorem feed_frame (m : Memory) (d : Word) (input : List UInt8) :
    Scan.Framed m (feed m d input) d 120 :=
  ShaStream.publish_frame _ _ _ _ _ (Sha256.pending_lt _)

/-- It appends to the stream. -/
private theorem feed_at (h : ShaStream.At m d msg) (fits : msg.length + input.length < 2 ^ 64) :
    ShaStream.At (feed m d input) d (msg ++ input) := by
  have total : readLE m (d + 104) 8 + word input.length = word (msg ++ input).length := by
    rw [h.total, List.length_append, word, word, word, BitVec.ofNat_add]
  rw [feed, h.buffered, h.words, total, ← Sha256.running_append, ← Sha256.pending_append]
  exact ShaStream.publish_at _ _ _ (by rwa [List.length_append]) h.variant

/-- The size of an output. -/
private theorem output_size (m : Memory) (o : Word) :
    (Serialize.Codec.encode (Spend.TxRead.output m o)).length ≤ 17 +
      (Spend.TxRead.slice m (o + 8)).length := by
  change (Serialize.Codec.encode (Spend.TxRead.output m o).value ++
    Serialize.Codec.encode (Spend.TxRead.output m o).scriptPubKey).length ≤ _
  have value : (Serialize.Codec.encode (Spend.TxRead.output m o).value).length = 8 :=
    Serialize.encodeBitVecLE_length 8 _
  have prefixed := CompactSize.encode_length_le
    (UInt64.ofNat (Spend.TxRead.output m o).scriptPubKey.code.val.length)
  rw [List.length_append, value, ← Script.Sighash.serializeScriptCode_eq_encode,
    Script.Sighash.serializeScriptCode, List.length_append]
  change 8 + (_ + (Spend.TxRead.slice m (o + 8)).length) ≤ _
  omega

/-- Every reply keeps the cache valid. -/
theorem steady (u : Usable p A) : SteadyCache p (library A) A.strict where
  records x mine := u.2.2 x mine
  reply s t _ reply cached := by
    obtain ⟨rfl, -, same | valid⟩ := reply
    · exact cached.same same
    · exact GoBump.cached_strict.mpr ((A.settled (p := p) (m := (plan A s).2.mem)
        (k := A.used (plan A s).2.mem) u.1).1.same valid)

/-- A write to a digest is an effect of the call. -/
private theorem fed (sink : GoSink p A.strict ⟨s.regs 2, depth, top⟩ I d msg s.mem)
    (fits : msg.length + input.length < 2 ^ 64) :
    Kept A s.mem (feed s.mem d input) ∧ ShaStream.At (feed s.mem d input) d (msg ++ input) ∧
      ∀ rs, (d, 120) ∈ rs →
        GoEffect p writerAssert A.strict (s.regs 2) rs 0 s.mem (feed s.mem d input) := by
  have frame := feed_frame s.mem d input
  exact ⟨kept_changes (.framed frame (.head _)) fun _ => owned sink.toGoOwned,
    feed_at sink.stream fits, fun rs mem => sink.toGoOwned.own mem (.framed frame (.head _))⟩

/-- The wire writers append to the digest. -/
theorem wire : WireCalls p (library A) A.strict depth fee where
  script I start msg input s e table sink fits _ _ _ _ _ actual _ := by
    have size := CompactSize.encode_length_le (UInt64.ofNat input.length)
    obtain ⟨kept, stream, effect⟩ := fed (input := Script.Sighash.serializeScriptCode input) sink
      (by rw [Script.Sighash.serializeScriptCode, List.length_append]; omega)
    refine answer (n := 0) (t := ret s 0 0 0 (feed s.mem (s.regs 11)
      (Script.Sighash.serializeScriptCode input))) ?_ free kept
      ⟨⟨rfl, rfl, rfl⟩, rfl, stream, (effect _ (.head _)).weaken (Nat.zero_le _)⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 17 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, ite_eq_left table.2, actual]
  output I start msg s e table sink fits _ _ _ _ _ _ _ _ := by
    obtain ⟨kept, stream, effect⟩ := fed (input := Serialize.Codec.encode
      (Spend.TxRead.output s.mem (s.regs 14))) sink (by
        have := output_size s.mem (s.regs 14)
        omega)
    refine answer (n := 0) (t := ret s 0 0 0 (feed s.mem (s.regs 11)
      (Serialize.Codec.encode (Spend.TxRead.output s.mem (s.regs 14))))) ?_ free kept
      ⟨⟨rfl, rfl, rfl⟩, rfl, stream, (effect _ (.head _)).weaken (Nat.zero_le _)⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 18 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, ite_eq_left table.2]

/-- newobject returns three bytes. -/
theorem header (u : Usable p A) : MakesHeader p (library A) A.strict depth := by
  intro I start s e type _ _ room
  have eq := plan_object (A := A) (n := 3) e.pc (by rw [type]; decide)
  obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, ⟨read, write, fresh, live⟩, effect⟩

/-- growslice moves the three bytes. -/
theorem lengthens (u : Usable p A) : GrowsHeader p (library A) A.strict depth := by
  intro I start s e _ _ _ type _ _ _ room
  have eq : plan A s = (24, ret s (A.top s.mem) 23 24
      (A.take s.mem 24 fun i => s.mem (s.regs 10 + word i))) := by
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 4 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, ite_eq_left type]
  obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 40)]) u room
      fun i => s.mem (s.regs 10 + word i)
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨read, write, fresh, live⟩,
    fun i hi => bytes i (by omega), effect⟩

/-- growsliceBuf moves the 23 bytes to the buffer. -/
theorem buffers : GrowsBuffer p (library A) A.strict depth := by
  intro I start s off e _ _ _ _ buffer _ _ _ _ _
  have frame := LegacyBuffer.move_frame s.mem (s.regs 2 + word off) (s.regs 10) 23
  have writes : Changes [(s.regs 2 + word off, 32)] s.mem
      (LegacyBuffer.move s.mem (s.regs 2 + word off) (s.regs 10) 23) :=
    Changes.framed (fun a n gap => frame a n fun j hj =>
      (show 23 ≤ 32 by decide).trans (gap j hj)) (.head _)
  have effect := (stacked (off := off) (k := 32) e (by omega) writes).mono
    (qs := [(s.regs 2 + 8, 56), (s.regs 2 + word off, 32)]) fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 32 by decide⟩
  refine answer (n := 0) (t := ret s (s.regs 2 + word off) 25 32
    (LegacyBuffer.move s.mem (s.regs 2 + word off) (s.regs 10) 23)) ?_ free
    (kept_changes writes fun _ => slots (off := off) (k := 32) e (by omega))
    ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, fun i hi => LegacyBuffer.move_byte i hi, effect⟩
  unfold plan
  dsimp only
  rw [e.pc]
  iterate 15 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, buffer]

/-- moveSliceNoScan copies the buffer to the heap. -/
theorem copies (u : Usable p A) : MovesSlice p (library A) A.strict depth := by
  intro I start s off e _ source _ _ _ room
  have eq : plan A s = (32, ret s (A.top s.mem) 25 32
      (A.take s.mem 32 fun i => s.mem (s.regs 2 + word off + word i))) := by
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 16 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, source]
  obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 32)]) u room
      fun i => s.mem (s.regs 2 + word off + word i)
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨read, write, fresh, live⟩, bytes, effect⟩

end BtcLean.Impl.ISA.RV64.Runtime
