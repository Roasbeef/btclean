import BtcLean.Impl.ISA.X86.CheckSigPush
import BtcLean.Impl.ISA.X86.NestedCompareCode
import BtcLean.Impl.ISA.X86.NestedReleaseCode
import BtcLean.Impl.ISA.X86.NestedRunCode
import BtcLean.Impl.ISA.X86.NestedVector

/-!
  # The unlocking script and the redeem script on x86-64

  For a nested witness program the unlocking script must be exactly one push
  of the redeem script. VerifyScript builds this push and compares the bytes.

  Checked claims:
  * The object holds the reference push of the redeem script.
  * The return address of the last call shows whether the unlocking script
    is this push.
  * The copy of the redeem script is released.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out stop out' dst new keep cp d : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l pl version cap cap' c : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

/-- The push has at most five bytes before the data. -/
theorem push_short (bytes : List UInt8) :
    (Script.pushEncoding bytes).length ≤ bytes.length + 5 := by
  unfold Script.pushEncoding
  dsimp only
  split
  · simp
  split
  · simp
  split <;> simp

/-- The slots that the push may change. -/
private abbrev buildSlots : List (Word × Nat) := [(18446744073709547312#64, 4304), (272#64, 32)]

/-- What it may change is in these slots. -/
private theorem push_ranges : pushRanges (R.sp + 18446744073709551536#64) (R.sp + 272#64) =
    spots R.sp buildSlots := by
  simp only [spots, buildSlots, pushRanges, List.map_cons, List.map_nil]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- New blocks come first in the list of the temporary blocks. -/
private theorem news_first {news : List (Word × Nat)} :
    (news ++ (verifyBlocks out cap rows out' cap' rows' temp ++ mine)).Perm
      (verifyBlocks out cap rows out' cap' rows' (news ++ temp) ++ mine) := by
  simp only [verifyBlocks, List.append_assoc]
  exact (List.perm_append_comm_assoc ..).trans
    (List.Perm.append_left _ (List.perm_append_comm_assoc ..))

/-- The variables after the push. -/
abbrev builtCells (R : VerifyCall) (keep cp size ptr : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  [(300#64, 4, size), (272#64, 8, ptr), (32#64, 8, R.sp + 208#64), (56#64, 8, keep),
    (208#64, 8, cp), (224#64, 8, cp + word l)]

/-- They lie above the scratch space. -/
theorem builtAbove {size ptr a : Word} : Above (builtCells R keep cp size ptr l ++
    nestCells R dst l version new pl a cap') :=
  nestAbove [(300#64, 4), (272#64, 8), (32#64, 8), (56#64, 8), (208#64, 8), (224#64, 8)] rfl
    (by decide)

/-- The object holds the push of the redeem script. -/
theorem nestedPushed (fixed : VerifyFixed p H lib S base start fs R)
    (h : Pushing p H S base start fs R mine (k + 1) code program dst new version keep out stop cap
      rows out' cap' rows' cp heap u) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (next : ∀ v d c, NestedSite fs R out stop out' (verifyEntry + 3225) v →
      v.regs 0 = R.sp + 272#64 →
      HeapScript v.mem (R.sp + 272#64) d c (Script.pushEncoding code) →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (builtCells R keep cp
        (readLE v.mem (R.sp + 300#64) 4) (readLE v.mem (R.sp + 272#64) 8) code.length ++
        nestCells R dst code.length version new program.length out' cap') out cap rows out' cap'
        rows' (scriptBlocks d c ++ (cp, code.length) :: (new, program.length) ::
          heldBlocks dst code.length) → Served p lib post v) : Served p lib post u := by
  have full : R.sp + 18446744073709551536#64 + 80#64 = R.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551536#64) (taken := 80)
    (low := 4224) full.symm (by decide) (by decide) (by decide)
  have h1 := h.stage
  have own : (cp, code.length) ∈ verifyBlocks out cap rows out' cap' rows'
      ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length) :=
    List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have inS : ∀ q ∈ spots R.sp buildSlots, Part q S := fun q mem =>
    (R.slots (by decide) q mem).trans fixed.frame.inside
  have low : R.sp + 18446744073709551536#64 - BitVec.ofNat 64 4224 =
      R.sp + 18446744073709547312#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine pushVector (sp := R.sp + 18446744073709551536#64) (vec := R.sp + 208#64) (ptr := cp)
    (sig := code) (obj := R.sp + 272#64) (g := u.regs) (m := heap) fixed.ses frame
    (by rw [full]; exact h.call) h.direction (by decide) h1.work (fixed.slot 272#64 32 (by decide))
    (by
      rw [low]
      exact (show SlotsApart (18446744073709547312#64, 4304) (272#64, 32) by decide).spots)
    ⟨.inl ⟨by simp, rfl, rfl, by
      rw [BitVec.add_assoc]
      exact h1.cells (300#64, 4, 0) (by simp)⟩, rfl⟩ ?_ (by omega) h.object h.vector
    fun v d c site result ext => ?_
  · rw [push_ranges]
    exact {
      read := span_part fixed.ses.read (fixed.slot 208#64 16 (by decide)) (by norm_num)
      own := h1.work.owned (r := (R.sp + 208#64, 16))
        ⟨S, List.mem_cons_self, fixed.slot 208#64 16 (by decide)⟩
      clear := fun q mem => spots_apart (zs := [(208#64, 16)]) (by decide) q mem _
        (List.mem_singleton_self _)
      first := h1.cells (208#64, 8, cp) (by simp)
      last := by
        rw [BitVec.add_assoc]
        exact h1.cells (216#64, 8, cp + word code.length) (by simp)
      readData := fixed.ses.readable h1.work (r := (cp, code.length)) ⟨_, List.mem_cons_of_mem _
        (List.mem_append_left _ own), .refl⟩ (lt_of_le_of_lt short (by decide))
      ownData := h1.state.owned own
      clearData := fun q mem => h1.away (inS q mem) _ own
      data := h.redeem
      small := lt_of_le_of_lt short (by decide) }
  rw [full] at site
  obtain ⟨script, work, trail⟩ := ext
  rw [push_ranges] at trail
  refine next v d c (h.after v site) result script ((h1.bytes (rs := []) (os := buildSlots) fixed
    (.inr (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) trail.keeps (by simp)
    (by decide) (by decide)).trans h.bytes) (h1.called fixed trail (spots_apart (by decide))
      (fun q mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) q mem⟩) ?_
      (work.perm news_first) fun b mem => (List.mem_append.mp mem).imp id id)
  have old : Cells v.mem R.sp ([(32#64, 8, R.sp + 208#64), (56#64, 8, keep), (208#64, 8, cp),
      (224#64, 8, cp + word code.length)] ++ nestCells R dst code.length version new
        program.length out' cap') := by
    have all := nestMore (extra := [(32#64, 8, R.sp + 208#64), (56#64, 8, keep), (208#64, 8, cp),
      (224#64, 8, cp + word code.length)]) (R := R) (dst := dst) (l := code.length)
      (version := version) (new := new) (pl := program.length) (a := out') (cap := cap')
      (slots := [(32#64, 8), (56#64, 8), (208#64, 8), (224#64, 8)]) rfl
    refine Cells.keeps (m := u.mem) (fun z mem => h1.cells z ?_) trail.keeps (fun q mem =>
      h1.work.owned ⟨S, List.mem_cons_self, (R.slots (fun o mem => ?_) q mem).trans
        fixed.frame.inside⟩) (spots_apart fun o mem z mem' => ?_)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto
    · exact (show ∀ o ∈ [((32#64 : Word), 8), (56#64, 8), (208#64, 8), (224#64, 8)] ++ nestSlots,
        (o.1 + 68560#64).toNat + o.2 ≤ 69328 by decide) o (all o mem)
    · exact (show ∀ o ∈ buildSlots, ∀ z ∈ [((32#64 : Word), 8), (56#64, 8), (208#64, 8),
        (224#64, 8)] ++ nestSlots, SlotsApart o z by decide) o mem z (all z mem')
  exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨rfl, old⟩⟩

end BtcLean.Impl.ISA.X86.ScriptHash
