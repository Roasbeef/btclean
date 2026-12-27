import BtcLean.Impl.ISA.RV64.Chain.LengthFrame
import BtcLean.Impl.ISA.RV64.Parse.HashInputs

/-!
  # The hash of one output in Core on RV64

  Checked claims:
  * `hashAmount`: the amount comes first.
  * `hashOutputSize`: the length of the script comes next.
  * `hashOutputBytes`: then its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h b flag last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {x : TxOut}

/-- The registers of the loop over the outputs. The current output is at `b`. -/
structure HashOutputRegs (r : Nat → Word) (cell flag b last : Word) (u : Nat → Word) : Prop where
  /-- The registers of the function. -/
  regs : HashRegs r cell flag u
  /-- The output. -/
  u8 : u 8 = b
  /-- The end of the outputs. -/
  u21 : u 21 = last
  /-- The largest script that is stored in its object. -/
  u20 : u 20 = 28#64
  /-- The place of an amount. -/
  u24 : u 24 = r 2 - 128#64

set_option maxRecDepth 65536 in
/-- The amount. -/
theorem hashAmount (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode x.value ++ left) heap)
    (row : OutputAt p b x heap) (regs : HashOutputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 298#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 312#64 ∧ HashOutputRegs r cell flag b last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ OutputAt p b x t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
  have ⟨⟨shown, fixed⟩, amount, _⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] heap out ∧
    readLE out (r 2 - 128#64) 8 = (x.value.toBitVec : BitVec (8 * 8)).setWidth 64 ∧
    OutputAt p b x out)
    ⟨by region, by rv_fact; exact (BitVec.setWidth_eq _).symm, row⟩
    fun m2 ⟨stores, value, row⟩ => ?_
  have s := s.stores sink stores
  refine (Hashing.write (al := 8) (n := 8) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) (encodeBitVecLE_length 8 _)
    (by rv_fact; exact spells_word (k := 8) (v := x.value.toBitVec) (by decide) (by rv_fact))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  refine .done ⟨at_.trans (by simp only [↓readPut]; rfl), ?_, s, row.frozen frozen⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact

set_option maxRecDepth 65536 in
/-- The length of the script. -/
theorem hashOutputSize (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (CompactSize.encode
      (UInt64.ofNat x.scriptPubKey.code.val.length) ++ left) heap)
    (row : OutputAt p b x heap) (regs : HashOutputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 312#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 330#64 ∧ HashOutputRegs r cell flag b last t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ OutputAt p b x t.mem := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
  have ⟨⟨shown, fixed⟩, _, script⟩ := row
  have code' := s.env.code .hashTx
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  rw [BitVec.add_assoc] at size
  change readLE heap (b + 36#64) 4 = v at size
  have finish (w : Nat → Word) (at_ : w 1 = coreRV64HashTxBase + 330#64) (w10 : w 10 = r 11)
      (w11 : w 11 = BitVec.ofNat 64 x.scriptPubKey.code.val.length)
      (regs : HashOutputRegs r cell flag b last w) :
      Leads p lib ⟨coreRV64WriteCompactBase, w, heap⟩ fun t =>
        t.pc = coreRV64HashTxBase + 330#64 ∧ HashOutputRegs r cell flag b last t.regs ∧
        Hashing p lib cell h r m message left t.mem ∧ OutputAt p b x t.mem := by
    refine (Hashing.compact sink short s (by rw [at_]; decide) regs.regs.u2 w10 w11
      (by omega)).bind fun t done => ?_
    obtain ⟨pc, w', m3⟩ := t
    obtain ⟨at', held, s, frozen, -⟩ := done
    dsimp only at at' held s frozen
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
    refine .done ⟨at'.trans at_, ?_, s, row.frozen frozen⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  rv_run code' 320
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 =
        BitVec.ofNat 64 x.scriptPubKey.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code'
    refine finish _ (by simp only [↓readPut]; rfl) (by rv_fact)
      (by rv_fact; exact up_down (by omega)) ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code'
    refine finish _ (by simp only [↓readPut]; rfl) (by rv_fact)
      (by
        simp only [↓readPut]
        rw [value]
        exact up_down (by omega)) ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact

/-- The function has hashed the output at `b` and goes on with the next one. -/
def OutputHashed (p : Permissions) (lib : Library) (cell h : Word) (r : Nat → Word) (m : Memory)
    (message left : List UInt8) (flag b last : Word) (heap : Memory) (t : State) : Prop :=
  t.pc = (if last = b + 40#64 then coreRV64HashTxBase + 350#64
    else coreRV64HashTxBase + 298#64) ∧ HashOutputRegs r cell flag (b + 40#64) last t.regs ∧
  Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem

set_option maxRecDepth 65536 in
/-- The bytes of the script. -/
theorem hashOutputBytes (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (x.scriptPubKey.code.val ++ left) heap)
    (row : OutputAt p b x heap) (regs : HashOutputRegs r cell flag b last u) :
    Leads p lib ⟨coreRV64HashTxBase + 330#64, u, heap⟩
      (OutputHashed p lib cell h r m message left flag b last heap) := by
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨⟨shown, fixed⟩, _, script⟩ := row
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  rw [BitVec.add_assoc] at size
  change readLE heap (b + 36#64) 4 = v at size
  have turn (w : Nat → Word) (out : Memory) (s : Hashing p lib cell h r m message left out)
      (frozen : Frozen p heap out) (regs : HashOutputRegs r cell flag b last w) :
      Leads p lib ⟨coreRV64HashTxBase + 290#64, w, out⟩
        (OutputHashed p lib cell h r m message left flag b last heap) := by
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
    have code' := s.env.code .hashTx
    rv_run code' 298 350
    refine .done ⟨rfl, ?_, s, frozen⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  have skip (w : Nat → Word) (out : Memory) (s : Hashing p lib cell h r m message left out)
      (frozen : Frozen p heap out) (regs : HashOutputRegs r cell flag b last w) :
      Leads p lib ⟨coreRV64HashTxBase + 342#64, w, out⟩
        (OutputHashed p lib cell h r m message left flag b last heap) := by
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
    have code' := s.env.code .hashTx
    rv_run code' 298 350
    refine .done ⟨rfl, ?_, s, frozen⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rv_fact
  have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
  have finish (w : Nat → Word) (data : Word) (at_ : w 1 = coreRV64HashTxBase + 290#64)
      (w10 : w 10 = h) (w11 : w 11 = data) (text : BytesAt p data x.scriptPubKey.code.val heap)
      (w12 : w 12 = BitVec.ofNat 64 x.scriptPubKey.code.val.length)
      (regs : HashOutputRegs r cell flag b last w) :
      Leads p lib ⟨CoreSha.Service.write.base, w, heap⟩
        (OutputHashed p lib cell h r m message left flag b last heap) := by
    have ⟨⟨shown', fixed'⟩, room, spells⟩ := text
    subst w11
    refine (Hashing.write (al := 1) (n := x.scriptPubKey.code.val.length) sink short s
      (by rw [at_]; decide) regs.regs.u2 w10 w12 rfl spells shown' (by region)
      (by region)).bind fun t done => ?_
    obtain ⟨pc, w', m3⟩ := t
    obtain ⟨at', held, s, frozen, -⟩ := done
    dsimp only at at' held s frozen
    have ⟨⟨u2, u9, u18, u19, u22, u23, kept⟩, u8, u21, u20, u24⟩ := regs
    obtain rfl : pc = coreRV64HashTxBase + 290#64 := at'.trans at_
    refine turn w' m3 s frozen ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  have none (zero : x.scriptPubKey.code.val.length = 0) :
      Hashing p lib cell h r m message left heap := by
    rwa [List.eq_nil_of_length_eq_zero zero, List.nil_append] at s
  obtain ⟨data, stored, text⟩ := script.stored
  rv_run code'
  rcases stored with ⟨size', few, rfl⟩ | ⟨size', ptr⟩
  · rw [show b + 8#64 + 28 = b + 36#64 by bv_omega, size] at size'
    subst size'
    rw [Tokenizer.word, narrow_ofNat, signed_small small, toNat_small (by omega),
      ite_eq_right (Nat.not_lt.mpr few)]
    rv_run code'
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine skip _ heap (none (ofNat_zero (by omega) zero)) (fun _ _ => rfl) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · rv_run code'
      refine finish _ (b + 8#64) (by simp only [↓readPut]; rfl) (by rv_fact) (by rv_fact) text
        (by rv_fact; exact up_down (by omega)) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · rw [show b + 8#64 + 28 = b + 36#64 by bv_omega, size] at size'
    subst size'
    have ⟨more, value⟩ := Core.Count.externalS small
    have more' : 28 < ((BitVec.setWidth 32 (Tokenizer.word
      (x.scriptPubKey.code.val.length + 29))).signExtend 64).toNat := more
    have value' : (((BitVec.setWidth 32 (Tokenizer.word (x.scriptPubKey.code.val.length +
      29))).signExtend 64 + 18446744073709551587#64).setWidth 32).signExtend 64 =
        BitVec.ofNat 64 x.scriptPubKey.code.val.length := value
    rw [ite_eq_left more']
    rv_run code'
    rw [value']
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine turn _ heap (none (ofNat_zero (by omega) zero)) (fun _ _ => rfl) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    · rv_run code'
      refine finish _ (data) (by simp only [↓readPut]; rfl) (by rv_fact) (by rv_fact) text
        (by rv_fact; exact up_down (by omega)) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
