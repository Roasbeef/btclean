import BtcLean.Impl.ISA.RV64.Chain.LengthFrame
import BtcLean.Impl.ISA.RV64.Parse.HashRegs
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The hash of one input in Core on RV64

  Checked claims:
  * `hashOutpoint`: the outpoint comes first.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h b flag last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {x : TxIn}

/-- The registers of the loop over the inputs. The current input is at `b`. -/
structure HashInputRegs (r : Nat → Word) (cell flag b last : Word) (u : Nat → Word) : Prop where
  /-- The registers of the function. -/
  regs : HashRegs r cell flag u
  /-- The input. -/
  u8 : u 8 = b
  /-- The end of the inputs. -/
  u21 : u 21 = last
  /-- The largest script that is stored in its object. -/
  u20 : u 20 = 28#64
  /-- The place of a sequence number. -/
  u24 : u 24 = r 2 - 136#64
  /-- The place of an index. -/
  u25 : u 25 = r 2 - 132#64

set_option maxRecDepth 65536 in
/-- The outpoint. -/
theorem hashOutpoint (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode x.prevout ++ left) heap)
    (row : InputAt p b x heap) (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 166#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 192#64 ∧ HashInputRegs r cell flag b last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ InputAt p b x t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
  have ⟨⟨shown, fixed⟩, txid, vout, _, _⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  rv_run code'
  replace s : Hashing p lib cell h r m message
      (x.prevout.txid.bytes ++ (Codec.encode x.prevout.vout ++ left)) heap := by
    rw [← List.append_assoc]
    exact s
  refine (Hashing.write (al := 1) (n := 32) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) x.prevout.txid.length_val (by rv_fact; exact txid) (by rv_side)
    (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  have row := row.frozen frozen
  have regs : HashInputRegs r cell flag b last w := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  obtain rfl : pc = coreRV64HashTxBase + 178#64 := at_.trans (by simp only [↓readPut]; rfl)
  clear held
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
  have ⟨⟨shown, fixed⟩, txid, vout, _, _⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE m1 (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] m1 out ∧
    readLE out (r 2 - 132#64) 4 = x.prevout.vout.toBitVec.setWidth 64 ∧
    InputAt p b x out)
    ⟨by region, by rv_fact; exact signed_word _, row⟩ fun m2 ⟨stores, value, row⟩ => ?_
  have s := s.stores sink stores
  refine (Hashing.write (al := 4) (n := 4) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) (encodeBitVecLE_length 4 _)
    (by rv_fact; exact spells_number (by rv_fact))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  refine .done ⟨at_.trans (by simp only [↓readPut]; rfl), ?_, s, row.frozen frozen⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact

set_option maxRecDepth 65536 in
/-- The length of the script. -/
theorem hashScriptSize (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (CompactSize.encode
      (UInt64.ofNat x.scriptSig.code.val.length) ++ left) heap)
    (row : InputAt p b x heap) (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 192#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 210#64 ∧ HashInputRegs r cell flag b last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ InputAt p b x t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
  have ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  have code' := s.env.code .hashTx
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  rw [BitVec.add_assoc] at size
  change readLE heap (b + 68#64) 4 = v at size
  have finish (w : Nat → Word) (at_ : w 1 = coreRV64HashTxBase + 210#64) (w10 : w 10 = r 11)
      (w11 : w 11 = BitVec.ofNat 64 x.scriptSig.code.val.length)
      (regs : HashInputRegs r cell flag b last w) :
      Leads p lib ⟨coreRV64WriteCompactBase, w, heap⟩ fun t =>
        t.pc = coreRV64HashTxBase + 210#64 ∧ HashInputRegs r cell flag b last t.regs ∧
        Hashing p lib cell h r m message left t.mem ∧ InputAt p b x t.mem := by
    refine (Hashing.compact sink short s (by rw [at_]; decide) regs.regs.u2 w10 w11
      (by omega)).bind fun t done => ?_
    obtain ⟨pc, w', m3⟩ := t
    obtain ⟨at', held, s, frozen, -⟩ := done
    dsimp only at at' held s frozen
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
    refine .done ⟨at'.trans at_, ?_, s, row.frozen frozen⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  rv_run code' 200
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 = BitVec.ofNat 64 x.scriptSig.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code'
    refine finish _ (by simp only [↓readPut]; rfl) (by rv_fact)
      (by rv_fact; exact up_down (by omega)) ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code'
    refine finish _ (by simp only [↓readPut]; rfl) (by rv_fact)
      (by
        simp only [↓readPut]
        rw [value]
        exact up_down (by omega)) ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The bytes of the script. -/
theorem hashScriptBytes (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (x.scriptSig.code.val ++ left) heap)
    (row : InputAt p b x heap) (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 210#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 144#64 ∧ HashInputRegs r cell flag b last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ InputAt p b x t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
  have ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  rw [BitVec.add_assoc] at size
  change readLE heap (b + 68#64) 4 = v at size
  have finish (w : Nat → Word) (data : Word) (at_ : w 1 = coreRV64HashTxBase + 144#64)
      (w10 : w 10 = h) (w11 : w 11 = data) (text : BytesAt p data x.scriptSig.code.val heap)
      (w12 : w 12 = BitVec.ofNat 64 x.scriptSig.code.val.length)
      (regs : HashInputRegs r cell flag b last w) :
      Leads p lib ⟨CoreSha.Service.write.base, w, heap⟩ fun t =>
        t.pc = coreRV64HashTxBase + 144#64 ∧ HashInputRegs r cell flag b last t.regs ∧
        Hashing p lib cell h r m message left t.mem ∧ InputAt p b x t.mem := by
    have ⟨⟨shown', fixed'⟩, room, spells⟩ := text
    subst w11
    refine (Hashing.write (al := 1) (n := x.scriptSig.code.val.length) sink short s
      (by rw [at_]; decide) regs.regs.u2 w10 w12 rfl spells shown' (by region)
      (by region)).bind fun t done => ?_
    obtain ⟨pc, w', m3⟩ := t
    obtain ⟨at', held, s, frozen, -⟩ := done
    dsimp only at at' held s frozen
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
    refine .done ⟨at'.trans at_, ?_, s, row.frozen frozen⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  have none (zero : x.scriptSig.code.val.length = 0) :
      Hashing p lib cell h r m message left heap := by
    rwa [List.eq_nil_of_length_eq_zero zero, List.nil_append] at s
  obtain ⟨data, stored, text⟩ := script.stored
  rv_run code' 144
  rcases stored with ⟨size', few, rfl⟩ | ⟨size', ptr⟩
  · rw [show b + 40#64 + 28 = b + 68#64 by bv_omega, size] at size'
    subst size'
    rw [Tokenizer.word, narrow_ofNat, signed_small small, toNat_small (by omega),
      ite_eq_left few]
    rv_run code' 144
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine .done ⟨rfl, ?_, none (ofNat_zero (by omega) zero), row⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
    · rv_run code' 144
      refine finish _ (b + 40#64) (by simp only [↓readPut]; rfl) (by rv_fact) (by rv_fact) text
        (by rv_fact; exact up_down (by omega)) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rw [show b + 40#64 + 28 = b + 68#64 by bv_omega, size] at size'
    subst size'
    have ⟨more, value⟩ := Core.Count.externalS small
    have more' : 28 < ((BitVec.setWidth 32 (Tokenizer.word
      (x.scriptSig.code.val.length + 29))).signExtend 64).toNat := more
    have value' : (((BitVec.setWidth 32 (Tokenizer.word (x.scriptSig.code.val.length +
      29))).signExtend 64 + 18446744073709551587#64).setWidth 32).signExtend 64 =
        BitVec.ofNat 64 x.scriptSig.code.val.length := value
    rw [ite_eq_right (Nat.not_le.mpr more')]
    rv_run code' 144
    rw [value']
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine .done ⟨rfl, ?_, none (ofNat_zero (by omega) zero), row⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
    · rv_run code' 144
      refine finish _ data (by simp only [↓readPut]; rfl) (by rv_fact) (by rv_fact) text
        (by rv_fact; exact up_down (by omega)) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The sequence number, and the step to the next input. -/
theorem hashSequence (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode x.sequence ++ left) heap)
    (row : InputAt p b x heap) (regs : HashInputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 144#64, u, heap⟩ fun t =>
      t.pc = (if last = b + 104#64 then coreRV64HashTxBase + 224#64
        else coreRV64HashTxBase + 166#64) ∧ HashInputRegs r cell flag (b + 104#64) last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24, u25⟩ := regs
  have ⟨⟨shown, fixed⟩, _, _, _, sequence⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] heap out ∧
    readLE out (r 2 - 136#64) 4 = x.sequence.toBitVec.setWidth 64)
    ⟨by region, by rv_fact; exact signed_word _⟩ fun m2 ⟨stores, value⟩ => ?_
  have fixed' := sink.quiet stores
  have s := s.stores sink stores
  refine (Hashing.write (al := 4) (n := 4) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) (encodeBitVecLE_length 4 _)
    (by rv_fact; exact spells_number (by rv_fact))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 162#64 := at_.trans (by simp only [↓readPut]; rfl)
  have w8 : w' 8 = b + 104#64 := by rv_fact
  have w21 : w' 21 = last := by rv_fact
  have code' := s.env.code .hashTx
  rv_run code' 166
  refine .done ⟨rfl, ?_, s, fixed'.trans frozen⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
