import BtcLean.Impl.ISA.X86.Parse.HashInputs
import BtcLean.Impl.ISA.RV64.Parse.HashOutputs

/-!
  # One output of a transaction hash on x86-64

  Checked claims:
  * `paidAmount`: the loop body of `SerializeTransaction` hashes the amount.
  * `paidScriptSize`, `paidScriptBytes`: it hashes the script with its length
    and steps to the next output.
  * `paidStep`: one pass of the loop hashes the whole output.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt OutputAt ScriptAt Spells changes_parts
  spells_across)
open BtcLean.Impl.ISA.RV64.Parse (encode_output spells_word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l b last : Word} {m heap : Memory}
  {r u w : Nat → Word} {message left : List UInt8} {f : Flags} {x : TxOut} {mark : Bool}

/-- The registers of the loop over the outputs. The current output is at `b`. -/
structure PaidRegs (r : Nat → Word) (b last : Word) (u : Nat → Word) : Prop where
  /-- The output. -/
  u14 : u 14 = b
  /-- The end of the outputs. -/
  u5 : u 5 = last
  /-- The place of an amount. -/
  u13 : u 13 = r 4 - 88#64

/-- A call keeps the registers of the loop. -/
theorem PaidRegs.same (regs : PaidRegs r b last u)
    (same : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) : PaidRegs r b last w :=
  ⟨(same 14 (by simp)).trans regs.u14, (same 5 (by simp)).trans regs.u5,
    (same 13 (by simp)).trans regs.u13⟩

set_option maxRecDepth 65536 in
/-- The amount. -/
theorem paidAmount (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x.value ++ left) mark u heap)
    (row : OutputAt (user p) b x m) (regs : PaidRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 397#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 422#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      PaidRegs r b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u14, u5, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, value, _⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 40) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 40) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine (s.write (al := 8) (n := 8) (back := 8540278#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) (by x_fact) (encodeBitVecLE_length 8 _) ?text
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
    exact spells_word (k := 8) (v := x.value.toBitVec) (by decide) (by
      x_fact
      exact (BitVec.setWidth_eq _).symm)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w', g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  exact ⟨at_, tls, s, regs.same kept⟩

set_option maxRecDepth 65536 in
/-- The length of the script. -/
theorem paidScriptSize (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++ left) mark u heap)
    (row : OutputAt (user p) b x m) (regs : PaidRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 422#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 444#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      PaidRegs r b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have ⟨u14, u5, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have ⟨⟨shown, fixed⟩, _, script⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 40) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 40) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have small := script.small
  obtain ⟨v, data, size, _, form⟩ := scriptFields script
  rw [show b + 8#64 + 28#64 = b + 36#64 by bv_omega] at size
  have low : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
    simp
  have value : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine (s.compact (n := x.scriptPubKey.code.val.length) (back := 8540300#64) sink short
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

/-- The test for the last output, behind the call that hashes a script. -/
theorem paidNext (s : HashBody p lib fs v h q r l m message left mark u heap)
    (regs : PaidRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 388#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 40#64 then coreAMD64HashTxBase + 470#64
        else coreAMD64HashTxBase + 397#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      PaidRegs r (b + 40#64) last t.regs := by
  have ⟨u14, u5, u13⟩ := regs
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine .done ⟨?_, rfl, s.moved fun j mem => ?_, ?_⟩
  · split <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  · constructor <;> simp [put, u5, u13]

set_option maxRecDepth 65536 in
/-- The bytes of the script, and the step to the next output. -/
theorem paidScriptBytes (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (x.scriptPubKey.code.val ++ left) mark u heap)
    (row : OutputAt (user p) b x m) (regs : PaidRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 444#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 40#64 then coreAMD64HashTxBase + 470#64
        else coreAMD64HashTxBase + 397#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      PaidRegs r (b + 40#64) last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have object : Owned (reads p) (writes p) 8 (h, 104) := object
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u14, u5, u13⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, _, script⟩ := row.frozen s.quiet
  have record : Shown (reads p) 8 (b, 40) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 40) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have small := script.small
  obtain ⟨k, data, size, text, form⟩ := scriptFields script
  rw [show b + 8#64 + 28#64 = b + 36#64 by bv_omega] at size
  have ⟨⟨seen, still⟩, room, spells⟩ := text
  have seen : Shown (reads p) 1 (data, x.scriptPubKey.code.val.length) := seen
  have clear : Apart (r 4 - 4312#64, 4320) (data, x.scriptPubKey.code.val.length) :=
    apart_fixed still stack.write Part.refl Part.refl
  have free : Apart (h, 104) (data, x.scriptPubKey.code.val.length) :=
    apart_fixed still object.write Part.refl Part.refl
  have low : BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := by
    simp
  have value : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have code' := s.hashing.env.code .hashTx
  have finish (w : Nat → Word) (g : Flags) (keeps : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j)
      (w4 : w 4 = r 4 - 144#64) (w7 : w 7 = h) (w6 : w 6 = data)
      (w2 : w 2 = BitVec.ofNat 64 x.scriptPubKey.code.val.length) (dir : Forward w) :
      Leads p lib ⟨Service.write.base, w, g, storeLE 8 heap (r 4 + -144#64) 8540244#64, fs⟩
        fun t => t.pc = (if last = b + 40#64 then coreAMD64HashTxBase + 470#64
            else coreAMD64HashTxBase + 397#64) ∧ t.fsBase = fs ∧
          HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
          PaidRegs r (b + 40#64) last t.regs := by
    refine (s.write (al := 1) (n := x.scriptPubKey.code.val.length) (back := 8540244#64) sink
      short (by region) ?flag ?link ?canonical dir keeps w4 w7 w2 rfl ?text ?src ?one ?two).bind
      fun t done => ?_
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
    subst at_ tls
    exact paidNext s (regs.same kept)
  have none (zero : x.scriptPubKey.code.val.length = 0) :
      HashBody p lib fs v h q r l m message left mark u heap := by
    rwa [List.eq_nil_of_length_eq_zero zero, List.nil_append] at s
  x_run code'
  rw [low, value]
  refine leads_branch (fun more => ?_) fun few => ?_
  · obtain ⟨-, rfl, place⟩ : 28 < k ∧ k = x.scriptPubKey.code.val.length + 29 ∧
        readLE heap (b + 8#64) 8 = data := by
      rcases form with ⟨few, -⟩ | external
      · omega
      · exact external
    x_run code'
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have : x.scriptPubKey.code.val.length + 29 = 29 := by
        rw [← value, zero]
        rfl
      refine paidNext ((none (by omega)).moved fun j mem => ?_)
        (by constructor <;> simp [put, u14, u5, u13])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
    x_run code'
    have length : BitVec.ofNat 32 (x.scriptPubKey.code.val.length + 29) - 29#32 =
        BitVec.ofNat 32 x.scriptPubKey.code.val.length := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    refine finish _ _ ?_ (by simp [put, BitVec.sub_eq_add_neg]) (by simp [put])
      (by simp [put]) (by
        simp only [↓readPut, length,
          narrow_length (by omega : x.scriptPubKey.code.val.length < 2 ^ 32)])
      (by simpa [Forward, put] using s.df)
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  · obtain ⟨-, rfl, place⟩ : k ≤ 28 ∧ k = x.scriptPubKey.code.val.length ∧ data = b + 8#64 := by
      rcases form with inline | ⟨more, -⟩
      · exact inline
      · omega
    x_run code'
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have : x.scriptPubKey.code.val.length = 0 := by
        rw [← value, zero]
        rfl
      x_run code'
      refine .done ⟨?_, rfl, (none this).moved fun j mem => ?_, ?_⟩
      · split <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
      · constructor <;> simp [put, u5, u13]
    x_run code'
    refine finish _ _ ?_ (by simp [put, BitVec.sub_eq_add_neg]) (by simp [put])
      (by simp [put, place])
      (by simp [put, narrow_length (by omega : x.scriptPubKey.code.val.length < 2 ^ 32)])
      (by simpa [Forward, put] using s.df)
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]

/-- One output, from the amount to the step. -/
theorem paidStep (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x ++ left) mark u heap)
    (row : OutputAt (user p) b x m) (regs : PaidRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 397#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 40#64 then coreAMD64HashTxBase + 470#64
        else coreAMD64HashTxBase + 397#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      PaidRegs r (b + 40#64) last t.regs := by
  rw [encode_output] at s
  refine (paidAmount sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u1, f1, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  refine (paidScriptSize sink short s row regs).bind fun t done => ?_
  obtain ⟨pc, u2, f2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  exact paidScriptBytes sink short s row regs

end BtcLean.Impl.ISA.X86.Parse
