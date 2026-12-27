import BtcLean.Impl.ISA.X86.Parse.HashCall
import BtcLean.Impl.ISA.RV64.Parse.HashInputs

/-!
  # One input of a transaction hash on x86-64

  Checked claims:
  * `spentOutpoint`: the loop body of `SerializeTransaction` hashes the id of
    the spent transaction and the number of the output.
  * `spentScriptSize`, `spentScriptBytes`: it hashes the script with its length.
  * `spentSequence`: it hashes the sequence number and steps to the next input.
  * `spentStep`: one pass of the loop hashes the whole input.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt InputAt ScriptAt Spells changes_parts
  spells_across spells_number)
open BtcLean.Impl.ISA.RV64.Parse (encode_input)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l b last : Word} {m heap : Memory}
  {r u w : Nat → Word} {message left : List UInt8} {f : Flags} {x : TxIn} {mark : Bool}

/-- The registers of the loop over the inputs. The current input is at `b`. -/
structure SpentRegs (r : Nat → Word) (b last : Word) (u : Nat → Word) : Prop where
  /-- The input. -/
  u15 : u 15 = b
  /-- The end of the inputs. -/
  u5 : u 5 = last
  /-- The place of an index. -/
  u14 : u 14 = r 4 - 92#64
  /-- The place of a sequence number. -/
  u13 : u 13 = r 4 - 96#64

/-- A call keeps the registers of the loop. -/
theorem SpentRegs.same (regs : SpentRegs r b last u)
    (same : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) : SpentRegs r b last w :=
  ⟨(same 15 (by simp)).trans regs.u15, (same 5 (by simp)).trans regs.u5,
    (same 14 (by simp)).trans regs.u14, (same 13 (by simp)).trans regs.u13⟩

/-- The function continues with other values in the registers that do not
hold its state. -/
theorem HashBody.moved (s : HashBody p lib fs v h q r l m message left mark u heap)
    (same : ∀ j ∈ [3, 4, 12, 48], w j = u j) :
    HashBody p lib fs v h q r l m message left mark w heap :=
  { s with
    u4 := (same 4 (by simp)).trans s.u4
    u3 := (same 3 (by simp)).trans s.u3
    u12 := (same 12 (by simp)).trans s.u12
    df := by
      have keep := s.df
      unfold Forward at keep ⊢
      rwa [same 48 (by simp)] }

set_option maxRecDepth 65536 in
/-- The outpoint. -/
theorem spentOutpoint (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x.prevout ++ left) mark u heap)
    (row : InputAt (user p) b x m) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 213#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 255#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      SpentRegs r b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u15, u5, u14, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, txid, vout, _, _⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 104) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 104) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have free : Apart (h, 104) (b, 104) := apart_fixed fixed object.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  replace s : HashBody p lib fs v h q r l m message
      (x.prevout.txid.bytes ++ (Codec.encode x.prevout.vout ++ left)) mark u heap := by
    rw [← List.append_assoc]
    exact s
  x_run code'
  refine (s.write (al := 1) (n := 32) (back := 8540086#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) (by x_fact) x.prevout.txid.length_val ?text ?src
    ?one ?two).bind fun t done => ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case text =>
    simp only [↓readPut]
    exact spells_across txid (rs := [(r 4 - 4312#64, 4248)]) (by region)
      x.prevout.txid.length_val (by region)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w, g1, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  subst at_ tls
  have regs := regs.same (w := w) fun j mem => (kept j mem).trans (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have ⟨w15, w5, w14, w13⟩ := regs
  have w4 := s.u4
  have w3 := s.u3
  have target' := s.target sink
  have ⟨_, txid, vout, _, _⟩ := row.frozen s.quiet
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine (s.write (al := 4) (n := 4) (back := 8540111#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) (by x_fact) (encodeBitVecLE_length 4 _) ?text
    ?src ?one ?two).bind fun t done => .done ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case text =>
    simp only [↓readPut]
    exact spells_number (by
      x_fact
      bv_decide)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w', g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  refine ⟨at_, tls, s, regs.same fun j mem => (kept j mem).trans ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A length of 32 bits, widened again. -/
theorem narrow_length {n : Nat} (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The length of a script that is stored outside of its object. -/
theorem narrow_biased {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 (n + 29)) + -29#64)) = BitVec.ofNat 64 n := by
  rw [narrow_length (by omega), BitVec.ofNat_add,
    show BitVec.ofNat 64 n + BitVec.ofNat 64 29 + -29#64 = BitVec.ofNat 64 n by bv_omega,
    show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by simp,
    narrow_length (by omega)]

/-- The size field of a script, and the place of its bytes. -/
theorem scriptFields {p : Permissions} {a : Word} {code : List UInt8}
    (script : ScriptAt (user p) a code heap) :
    ∃ v data, readLE heap (a + 28#64) 4 = BitVec.ofNat 64 v ∧ BytesAt (user p) data code heap ∧
      (v ≤ 28 ∧ v = code.length ∧ data = a ∨
        28 < v ∧ v = code.length + 29 ∧ readLE heap a 8 = data) := by
  obtain ⟨data, stored, text⟩ := script.stored
  rcases stored with ⟨size, few, place⟩ | ⟨size, place⟩
  · exact ⟨_, data, size, text, .inl ⟨few, rfl, place.symm⟩⟩
  exact ⟨_, data, size, text, .inr ⟨by omega, rfl, place⟩⟩

set_option maxRecDepth 65536 in
/-- The length of the script. -/
theorem spentScriptSize (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length) ++ left) mark u heap)
    (row : InputAt (user p) b x m) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 255#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 277#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      SpentRegs r b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have ⟨u15, u5, u14, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 104) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 104) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have small := script.small
  obtain ⟨v, data, size, _, form⟩ := scriptFields script
  rw [show b + 40#64 + 28#64 = b + 68#64 by bv_omega] at size
  have low : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
    simp
  have value : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine (s.compact (n := x.scriptSig.code.val.length) (back := 8540133#64) sink short
    (by region) ?flag ?link ?canonical ?df ?keeps (by x_fact) (by x_fact) ?length (by omega)).bind
    fun t done => .done ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case length =>
    simp only [↓readPut, low, value]
    rcases form with ⟨few, rfl, -⟩ | ⟨more, rfl, -⟩
    · rw [ite_eq_right (Nat.not_lt.mpr few), narrow_length (by omega)]
    · rw [ite_eq_left more]
      exact narrow_biased small
  obtain ⟨pc, w', g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  refine ⟨at_, tls, s, regs.same fun j mem => (kept j mem).trans ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 65536 in
/-- The bytes of the script. -/
theorem spentScriptBytes (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (x.scriptSig.code.val ++ left) mark u heap)
    (row : InputAt (user p) b x m) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 277#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 179#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      SpentRegs r b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have object : Owned (reads p) (writes p) 8 (h, 104) := object
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u15, u5, u14, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 104) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 104) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have small := script.small
  obtain ⟨k, data, size, text, form⟩ := scriptFields script
  rw [show b + 40#64 + 28#64 = b + 68#64 by bv_omega] at size
  have ⟨⟨seen, still⟩, room, spells⟩ := text
  have seen : Shown (reads p) 1 (data, x.scriptSig.code.val.length) := seen
  have clear : Apart (r 4 - 4312#64, 4320) (data, x.scriptSig.code.val.length) :=
    apart_fixed still stack.write Part.refl Part.refl
  have free : Apart (h, 104) (data, x.scriptSig.code.val.length) :=
    apart_fixed still object.write Part.refl Part.refl
  have low : BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := by
    simp
  have value : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have code' := s.hashing.env.code .hashTx
  have finish (w : Nat → Word) (g : Flags) (keeps : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j)
      (w4 : w 4 = r 4 - 144#64) (w7 : w 7 = h) (w6 : w 6 = data)
      (w2 : w 2 = BitVec.ofNat 64 x.scriptSig.code.val.length) (dir : Forward w) :
      Leads p lib ⟨Service.write.base, w, g, storeLE 8 heap (r 4 + -144#64) 8540035#64, fs⟩
        fun t => t.pc = coreAMD64HashTxBase + 179#64 ∧ t.fsBase = fs ∧
          HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
          SpentRegs r b last t.regs := by
    refine (s.write (al := 1) (n := x.scriptSig.code.val.length) (back := 8540035#64) sink short
      (by region) ?flag ?link ?canonical dir keeps w4 w7 w2 rfl ?text ?src ?one ?two).bind
      fun t done => .done ?_
    case flag =>
      rw [← s.flag]
      x_fact
    case link =>
      rw [w4]
      x_fact
    case canonical =>
      unfold Canonical
      decide
    case text =>
      rw [w6]
      exact spells_across spells (rs := [(r 4 - 4312#64, 4248)]) (by region) rfl (by region)
    case src =>
      rw [w6]
      exact seen
    case one =>
      rw [w6]
      region
    case two =>
      rw [w6]
      exact free
    obtain ⟨pc, w', g2, m2, fs2⟩ := t
    obtain ⟨at_, tls, s, kept⟩ := done
    dsimp only at at_ tls s kept
    exact ⟨at_, tls, s, regs.same (w := w') kept⟩
  have none (zero : x.scriptSig.code.val.length = 0) :
      HashBody p lib fs v h q r l m message left mark u heap := by
    rwa [List.eq_nil_of_length_eq_zero zero, List.nil_append] at s
  have moved (zero : x.scriptSig.code.val.length = 0) (a : Word) :
      HashBody p lib fs v h q r l m message left mark (put u 2 a) heap ∧
        SpentRegs r b last (put u 2 a) :=
    ⟨(none zero).moved fun j mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> simp [put],
      regs.same fun j mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]⟩
  x_run code'
  rw [low, value]
  refine leads_branch (fun few => ?_) fun more => ?_
  · obtain ⟨-, rfl, place⟩ : k ≤ 28 ∧ k = x.scriptSig.code.val.length ∧ data = b + 40#64 := by
      rcases form with inline | ⟨more, -⟩
      · exact inline
      · omega
    x_run code'
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have : x.scriptSig.code.val.length = 0 := by
        rw [← value, zero]
        rfl
      exact .done ⟨rfl, rfl, moved this _⟩
    x_run code'
    refine finish _ _ ?_ (by simp [put, BitVec.sub_eq_add_neg]) (by simp [put])
      (by simp [put, place])
      (by simp [put, narrow_length (by omega : x.scriptSig.code.val.length < 2 ^ 32)])
      (by simpa [Forward, put] using s.df)
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  · obtain ⟨-, rfl, place⟩ : 28 < k ∧ k = x.scriptSig.code.val.length + 29 ∧
        readLE heap (b + 40#64) 8 = data := by
      rcases form with ⟨few, -⟩ | external
      · omega
      · exact external
    x_run code'
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have : x.scriptSig.code.val.length + 29 = 29 := by
        rw [← value, zero]
        rfl
      exact .done ⟨rfl, rfl, moved (by omega) _⟩
    x_run code'
    have length : BitVec.ofNat 32 (x.scriptSig.code.val.length + 29) - 29#32 =
        BitVec.ofNat 32 x.scriptSig.code.val.length := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    refine finish _ _ ?_ (by simp [put, BitVec.sub_eq_add_neg]) (by simp [put])
      (by simp [put]) (by
        simp only [↓readPut, length,
          narrow_length (by omega : x.scriptSig.code.val.length < 2 ^ 32)])
      (by simpa [Forward, put] using s.df)
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]

set_option maxRecDepth 65536 in
/-- The sequence number, and the step to the next input. -/
theorem spentSequence (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x.sequence ++ left) mark u heap)
    (row : InputAt (user p) b x m) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 179#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 104#64 then coreAMD64HashTxBase + 304#64
        else coreAMD64HashTxBase + 213#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      SpentRegs r (b + 104#64) last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u15, u5, u14, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, _, _, _, sequence⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 104) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 104) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  have next : HashBody p lib fs v h q r l m message (Codec.encode x.sequence ++ left) mark
      (put u 15 (b + 104#64)) heap := s.moved fun j mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  x_run code'
  refine (next.write (al := 4) (n := 4) (back := 8540064#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) (by x_fact) (encodeBitVecLE_length 4 _) ?text
    ?src ?one ?two).bind fun t done => ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case text =>
    simp only [↓readPut]
    exact spells_number (by
      x_fact
      bv_decide)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w', g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  subst at_ tls
  have w15 : w' 15 = b + 104#64 := (kept 15 (by simp)).trans (by simp [put])
  have w5 : w' 5 = last := (kept 5 (by simp)).trans (by simp [put, u5])
  have regs : SpentRegs r (b + 104#64) last w' :=
    ⟨w15, w5, (kept 14 (by simp)).trans (by simp [put, u14]),
      (kept 13 (by simp)).trans (by simp [put, u13])⟩
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine .done ⟨?_, rfl, s, regs⟩
  split <;> rfl

/-- One input, from the outpoint to the step. -/
theorem spentStep (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x ++ left) mark u heap)
    (row : InputAt (user p) b x m) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 213#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 104#64 then coreAMD64HashTxBase + 304#64
        else coreAMD64HashTxBase + 213#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      SpentRegs r (b + 104#64) last t.regs := by
  rw [encode_input] at s
  refine (spentOutpoint sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u1, f1, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  refine (spentScriptSize sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u2, f2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  refine (spentScriptBytes sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u3, f3, m3, fs3⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  exact spentSequence sink short s row regs

end BtcLean.Impl.ISA.X86.Parse
