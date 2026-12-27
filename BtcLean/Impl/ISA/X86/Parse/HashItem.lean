import BtcLean.Impl.ISA.X86.Parse.HashOutputs
import BtcLean.Impl.ISA.RV64.Parse.HashStack

/-!
  # One witness item of a transaction hash on x86-64

  Checked claims:
  * `itemSize`: the loop body of `SerializeTransaction` over the items of a
    witness stack hashes the length of the item.
  * `itemBytes`: it hashes the bytes and steps to the next item.
  * `itemStep`: one pass of the loop hashes the whole item.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt ItemAt Spells changes_parts
  spells_across)
open BtcLean.Impl.ISA.RV64.Parse (encode_code)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l b last : Word} {m heap : Memory}
  {r u w : Nat → Word} {message left : List UInt8} {f : Flags} {x : CountedList UInt8} {i : Nat}
  {mark : Bool}

/-- The registers of the loop over the items. The current item is at `b` and it
belongs to the input number `i`. -/
structure ItemRegs (i : Nat) (b last : Word) (u : Nat → Word) : Prop where
  /-- The item. -/
  u15 : u 15 = b
  /-- The end of the items. -/
  u5 : u 5 = last
  /-- The number of the input. -/
  u13 : u 13 = BitVec.ofNat 64 i
  /-- The offset of the input. -/
  u14 : u 14 = BitVec.ofNat 64 (104 * i)

/-- A call keeps the registers of the loop. -/
theorem ItemRegs.same (regs : ItemRegs i b last u)
    (same : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) : ItemRegs i b last w :=
  ⟨(same 15 (by simp)).trans regs.u15, (same 5 (by simp)).trans regs.u5,
    (same 13 (by simp)).trans regs.u13, (same 14 (by simp)).trans regs.u14⟩

/-- The step to the next item. -/
theorem itemNext (s : HashBody p lib fs v h q r l m message left mark u heap)
    (regs : ItemRegs i b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 607#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 24#64 then coreAMD64HashTxBase + 616#64
        else coreAMD64HashTxBase + 568#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ItemRegs i (b + 24#64) last t.regs := by
  have ⟨u15, u5, u13, u14⟩ := regs
  have code' := s.hashing.env.code .hashTx
  x_run code'
  have next (w : Nat → Word) (same : ∀ j ∈ [3, 4, 5, 12, 13, 14, 48], w j = u j)
      (w15 : w 15 = b + 24#64) :
      HashBody p lib fs v h q r l m message left mark w heap ∧ ItemRegs i (b + 24#64) last w :=
    ⟨s.moved fun j mem => same j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega),
      w15, (same 5 (by simp)).trans u5, (same 13 (by simp)).trans u13,
      (same 14 (by simp)).trans u14⟩
  have kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 48], put u 15 (b + 24#64) j = u j := by
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  refine leads_branch (fun same => ?_) fun differ => ?_
  · exact .done ⟨(ite_eq_left same).symm, rfl, next _ kept (by simp [put])⟩
  · exact .done ⟨(ite_eq_right differ).symm, rfl, next _ kept (by simp [put])⟩

set_option maxRecDepth 65536 in
/-- The length of the item. -/
theorem itemSize (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (few : x.val.length < 2 ^ 32)
    (s : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat x.val.length) ++ left) mark u heap)
    (row : ItemAt (user p) b x.val m) (regs : ItemRegs i b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 568#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 583#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ItemRegs i b last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have ⟨u15, u5, u13, u14⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have ⟨⟨shown, fixed⟩, a, start, stop, _⟩ := row.frozen s.quiet
  have header : Shown (reads p) 8 (b, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine (s.compact (n := x.val.length) (back := 8540439#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) ?length few).bind fun t done => .done ?_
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
    simp [put]
  obtain ⟨pc, w', g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  exact ⟨at_, tls, s, regs.same kept⟩

set_option maxRecDepth 65536 in
/-- The bytes of the item, and the step to the next one. -/
theorem itemBytes (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (x.val ++ left) mark u heap)
    (row : ItemAt (user p) b x.val m) (regs : ItemRegs i b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 583#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 24#64 then coreAMD64HashTxBase + 616#64
        else coreAMD64HashTxBase + 568#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ItemRegs i (b + 24#64) last t.regs := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have object : Owned (reads p) (writes p) 8 (h, 104) := object
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨u15, u5, u13, u14⟩ := regs
  have u4 := s.u4
  have u3 := s.u3
  have target' := s.target sink
  have ⟨⟨shown, fixed⟩, a, start, stop, text⟩ := row.frozen s.quiet
  have header : Shown (reads p) 8 (b, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (b, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have ⟨⟨seen, still⟩, room, spells⟩ := text
  have seen : Shown (reads p) 1 (a, x.val.length) := seen
  have clear : Apart (r 4 - 4312#64, 4320) (a, x.val.length) :=
    apart_fixed still stack.write Part.refl Part.refl
  have free : Apart (h, 104) (a, x.val.length) :=
    apart_fixed still object.write Part.refl Part.refl
  have code' := s.hashing.env.code .hashTx
  x_run code'
  refine leads_branch (fun same => ?_) fun differ => ?_
  · have none : x.val.length = 0 := by
      have eq := congrArg BitVec.toNat same
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
      omega
    have s' : HashBody p lib fs v h q r l m message left mark u heap := by
      rwa [List.eq_nil_of_length_eq_zero none, List.nil_append] at s
    refine itemNext (s'.moved fun j mem => ?_) (by constructor <;> simp [put, u15, u5, u13, u14])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  · x_run code'
    refine (s.write (al := 1) (n := x.val.length) (back := 8540463#64) sink short (by region)
      ?flag ?link ?canonical ?df ?keeps (by x_fact) (by x_fact) ?size rfl ?text ?src ?one ?two).bind
      fun t done => ?_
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
    case size => simp [put]
    case text =>
      simp only [↓readPut]
      exact spells_across spells (rs := [(r 4 - 4312#64, 4248)]) (by region) rfl (by region)
    case src => x_side
    case one => x_side
    case two => x_side
    obtain ⟨pc, w', g2, m2, fs2⟩ := t
    obtain ⟨at_, tls, s, kept⟩ := done
    dsimp only at at_ tls s kept
    subst at_ tls
    exact itemNext s (regs.same kept)

/-- One item. -/
theorem itemStep (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (few : x.val.length < 2 ^ 32)
    (s : HashBody p lib fs v h q r l m message (Codec.encode x ++ left) mark u heap)
    (row : ItemAt (user p) b x.val m) (regs : ItemRegs i b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 568#64, u, f, heap, fs⟩ fun t =>
      t.pc = (if last = b + 24#64 then coreAMD64HashTxBase + 616#64
        else coreAMD64HashTxBase + 568#64) ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ItemRegs i (b + 24#64) last t.regs := by
  rw [encode_code, List.append_assoc] at s
  refine (itemSize sink short few s row regs).bind fun t done => ?_
  obtain ⟨pc, u1, f1, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, regs⟩ := done
  dsimp only at at_ tls s regs
  subst at_ tls
  exact itemBytes sink short s row regs

end BtcLean.Impl.ISA.X86.Parse
