import BtcLean.Impl.ISA.RV64.Parse.HashInput
import BtcLean.Impl.ISA.RV64.Parse.InputBatch

/-!
  # The hash of the inputs in Core on RV64

  Checked claims:
  * `hashInputs`: the number of inputs and the inputs come next.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h b flag last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {x : TxIn} {xs : List TxIn}

/-- A script is its length and its bytes. -/
theorem encode_code (code : CountedList UInt8) : Codec.encode code =
    CompactSize.encode (UInt64.ofNat code.val.length) ++ code.val := by
  change CompactSize.encode _ ++ encodeElems _ = _
  rw [Packed.encodeElems_uint8]

/-- An input has five parts. -/
theorem encode_input (x : TxIn) (left : List UInt8) : Codec.encode x ++ left =
    Codec.encode x.prevout ++ (CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length) ++
      (x.scriptSig.code.val ++ (Codec.encode x.sequence ++ left))) := by
  change (Codec.encode x.prevout ++ (Codec.encode x.scriptSig.code ++ Codec.encode x.sequence)) ++
    left = _
  rw [encode_code]
  simp only [List.append_assoc]

/-- One input. -/
theorem hashInputStep (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode x ++ left) heap)
    (row : InputAt p b x heap) (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 166#64, u, heap⟩ fun t =>
      t.pc = (if last = b + 104#64 then coreRV64HashTxBase + 224#64
        else coreRV64HashTxBase + 166#64) ∧ HashInputRegs r cell flag (b + 104#64) last t.regs ∧
      Hashing p lib cell h r m message left t.mem := by
  rw [encode_input] at s
  refine (hashOutpoint sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨at_, regs, s, row⟩ := done
  dsimp only at at_ regs s row
  subst at_
  refine (hashScriptSize sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  obtain ⟨at_, regs, s, row⟩ := done
  dsimp only at at_ regs s row
  subst at_
  refine (hashScriptBytes sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u3, m3⟩ := t
  obtain ⟨at_, regs, s, row⟩ := done
  dsimp only at at_ regs s row
  subst at_
  exact (hashSequence sink short s row regs).mono fun t ⟨at_, regs, s, _⟩ => ⟨at_, regs, s⟩

/-- The loop over the inputs. -/
theorem hashInputLoop (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (encodeElems (x :: xs) ++ left) heap)
    (rows : Rows p (InputAt p) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length))
    (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 166#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 224#64 ∧ HashRegs r cell flag t.regs ∧ t.regs 20 = 28#64 ∧
      Hashing p lib cell h r m message left t.mem := by
  induction xs generalizing x b u heap with
  | nil =>
    refine (hashInputStep (left := left) sink short (by simpa [encodeElems] using s) rows.1
      regs).mono
      fun t done => ?_
    obtain ⟨at_, regs, s⟩ := done
    rw [ite_eq_left (show last = b + 104#64 from end_)] at at_
    exact ⟨at_, regs.regs, regs.u20, s⟩
  | cons y xs ih =>
    rw [encodeElems, List.append_assoc] at s
    refine ((hashInputStep (left := encodeElems (y :: xs) ++ left) sink short s rows.1 regs).frozen
      s.env.host.keep).bind
      fun t done => ?_
    obtain ⟨pc, u1, m1⟩ := t
    obtain ⟨⟨at_, regs, s⟩, frozen⟩ := done
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at at_
    dsimp only at at_ regs s frozen
    subst at_
    refine ih s (rows.2.frozen frozen) (next_room room) (end_.trans ?_) regs
    rw [BitVec.add_assoc]
    exact next_rows

set_option maxRecDepth 65536 in
/-- The number of inputs and the inputs. -/
theorem hashInputs {ins : CountedList TxIn} (sink : HashSink p r (r 11) h 4320 m)
    (short : message.length < 2 ^ 63) (few : ins.val.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (Codec.encode ins ++ left) heap)
    (vector : VectorAt p (InputAt p) 104 (r 10) ins.val heap) (u2 : u 2 = r 2 - 160#64)
    (u9 : u 9 = r 11) (u18 : u 18 = flag) (u19 : u 19 = r 10) (u23 : u 23 = cell)
    (kept : Keeps [3, 4, 26, 27] u r) :
    Leads p lib ⟨coreRV64HashTxBase + 74#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 224#64 ∧ HashRegs r cell flag t.regs ∧
      Hashing p lib cell h r m message left t.mem := by
  obtain ⟨given, b, first, last, room, rows⟩ := vector
  have ⟨shown, fixed⟩ := given
  have ⟨words, _, _⟩ := s.env.rows.words
  have ⟨wordShown, wordFixed, word⟩ := words
  have code' := s.env.code .hashTx
  rv_run code'
  rw [add_sub_cancel_word, input_count (by omega)]
  rw [show Codec.encode ins = CompactSize.encode (UInt64.ofNat ins.val.length) ++
    encodeElems ins.val from rfl, List.append_assoc] at s
  refine (Hashing.compact sink short s (by rv_fact; decide) (by rv_fact) (by rv_fact) (by rv_fact)
    few).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 104#64 := at_.trans (by simp only [↓readPut]; rfl)
  have rows := rows.frozen frozen
  have first : readLE m1 (r 10) 8 = b := (given.first frozen 8 (by decide)).trans first
  have last : readLE m1 (r 10 + 8#64) 8 = b + BitVec.ofNat 64 (104 * ins.val.length) :=
    (given.field frozen 8 8 (by decide)).trans last
  have w2 : w 2 = r 2 - 160#64 := by rv_fact
  have w9 : w 9 = r 11 := by rv_fact
  have w18 : w 18 = flag := by rv_fact
  have w19 : w 19 = r 10 := by rv_fact
  have w22 : w 22 = 5675921253449092805#64 := by rv_fact
  have w23 : w 23 = cell := by rv_fact
  have wk : Keeps [3, 4, 26, 27] w r := by rv_keeps
  have code' := s.env.code .hashTx
  rv_run code' 166
  have regs : HashRegs r cell flag w := ⟨w2, w9, w18, w19, w22, w23, wk⟩
  cases found : ins.val with
  | nil =>
    rw [found] at s
    rw [ite_eq_left (by simp)]
    refine .done ⟨rfl, ?_, s⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  | cons x xs =>
    rw [found] at s rows room
    have some : b ≠ b + BitVec.ofNat 64 (104 * (x :: xs).length) := by
      have := offsets_ne (b := b) (o := 0) (q := 104 * (x :: xs).length)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons] at room ⊢; omega)
      rwa [BitVec.add_zero] at this
    rw [ite_eq_right some]
    rv_run code' 166
    refine (hashInputLoop sink short s rows room rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun t done =>
      ⟨done.1, done.2.1, done.2.2.2⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Parse
