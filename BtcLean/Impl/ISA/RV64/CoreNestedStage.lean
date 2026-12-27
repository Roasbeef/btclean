import BtcLean.Impl.ISA.RV64.CoreNestedCode
import BtcLean.Impl.ISA.RV64.CoreWitnessFound

/-!
  # The state during the nested witness branch on RV64

  If the redeem script is a witness program, VerifyScript compares the
  unlocking script with a push of the redeem script and runs the program.
  This module describes the registers and the variables between two steps.

  Checked claims:
  * Steps in the frame, calls and storage requests keep the state.
  * The bytes in the frame or in a block survive steps elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' new dst back a : Word} {R : VerifyCall}
  {mine temp more rs os slots : List (Word × Nat)} {k l n pl version cap cap' : Nat}
  {rows rows' : List StackRow} {vals news extra : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The registers between two steps of the nested branch, for a copy of `n`
elements with the capacity `cap`. -/
abbrev VerifyCall.nesting (R : VerifyCall) (out : Word) (n cap : Nat) : List (Nat × Word) :=
  R.nested out (out + word (24 * n)) (out + word (24 * cap))

/-- The variables that the branch needs to the end. The version and the
bounds of the program come from IsWitnessProgram. -/
def nestCells (R : VerifyCall) (dst : Word) (l version : Nat) (new : Word) (pl : Nat) :
    List (Word × Nat × Word) :=
  (52#64, 4, word version) :: (104#64, 8, new) :: (112#64, 8, new + word pl) ::
    (120#64, 8, new + word pl) :: (0#64, 8, R.sp + 104#64) :: (180#64, 4, heldSize l) ::
    ((if l ≤ 28 then [] else [(152#64, 8, dst)]) ++ R.cells)

/-- All slots that these variables can have. -/
def nestSlots : List (Word × Nat) :=
  [(52#64, 4), (104#64, 8), (112#64, 8), (120#64, 8), (0#64, 8), (180#64, 4), (152#64, 8),
    (600#64, 8), (616#64, 8), (624#64, 8), (632#64, 8), (640#64, 8), (648#64, 8), (656#64, 8),
    (664#64, 8), (672#64, 8), (680#64, 8), (688#64, 8), (696#64, 8), (704#64, 8), (712#64, 8)]

/-- The variables have no others. -/
theorem nestSlots_all : ∀ z ∈ cellSlots (nestCells R dst l version new pl), z ∈ nestSlots := by
  have split_ : cellSlots (nestCells R dst l version new pl) = (52#64, 4) :: (104#64, 8) ::
      (112#64, 8) :: (120#64, 8) :: (0#64, 8) :: (180#64, 4) ::
      (cellSlots (if l ≤ 28 then [] else [(152#64, 8, dst)]) ++ cellSlots R.cells) := by
    simp [nestCells, cellSlots]
  rw [split_, cells_slots]
  split
  · dsimp only [cellSlots, List.map_nil, List.nil_append]
    decide
  · rw [show cellSlots [((152#64 : Word), 8, dst)] = [(152#64, 8)] from rfl]
    decide

/-- More variables of a step. -/
theorem nestMore (same : cellSlots extra = slots) :
    ∀ z ∈ cellSlots (extra ++ nestCells R dst l version new pl), z ∈ slots ++ nestSlots := by
  intro z mem
  rw [cellSlots, List.map_append, List.mem_append] at mem
  exact List.mem_append.mpr (mem.imp (fun mem => same ▸ mem) (nestSlots_all z))

/-- They lie above the scratch space. -/
theorem nestAbove (slots : List (Word × Nat)) (same : cellSlots extra = slots)
    (above : ∀ z ∈ slots ++ nestSlots, SlotsApart (18446744073709547520#64, 4096) z ∧
      (z.1 + 68496#64).toNat + z.2 ≤ 69216) :
    Above (extra ++ nestCells R dst l version new pl) :=
  fun z mem => above z (nestMore same z mem)

/-- Stores to other slots replace the variables of the last step. -/
theorem VerifyStage.turn
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (keep : Changes (spots R.sp os) m heap)
    (slots : List (Word × Nat)) (same : cellSlots extra = slots)
    (sub : ∀ v ∈ extra ++ nestCells R dst l version new pl, v ∈ vals)
    (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots ++ (slots ++ nestSlots), SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) (cells : Cells heap R.sp news) :
    VerifyStage H S base start R mine k heap
      (news ++ (extra ++ nestCells R dst l version new pl)) out cap rows out' cap' rows' temp := by
  refine h.changes fixed keep (fun o mem z mem' => gap o mem z (List.mem_append_left _ mem')) fit
    fun v mem => (List.mem_append.mp mem).elim (cells v) (Cells.changes (fun v mem =>
      h.cells v (sub v mem)) keep (spots_apart fun o mem z mem' => gap o mem z
        (List.mem_append_right _ (nestMore same z mem'))) v)

/-- The order of the temporary blocks does not matter. -/
theorem VerifyStage.permTemp
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (order : temp.Perm more) :
    VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' more := by
  have whole := ((order.append_left (stackBlocks out' cap' rows')).append_left
    (stackBlocks out cap rows))
  obtain ⟨names, trail, listed⟩ := h.trail
  exact { h with
    work := h.work.perm (whole.append_right mine)
    trail := ⟨names, trail, fun b mem => listed b (whole.mem_iff.mpr mem)⟩ }

/-- operator new adds a temporary block. A large request uses up several units
of the room. -/
theorem VerifyStage.createLarge
    (h : VerifyStage H S base start R mine (k + units n) u.mem vals out cap rows out' cap' rows'
      temp)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite R.sp g back v → v.regs 10 ≠ 0 →
      H.Keeps (spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows'
        ((v.regs 10, n) :: temp) → Served p lib post v) : Served p lib post u :=
  h.state.createLarge fixed above call even count pos limit fun v site grant state =>
    next v site grant.nonzero grant.keeps (h.resume (rs := []) (os := scratchSlots) fixed
      grant.keeps (by simp) (by decide) (by decide) (state.perm temporary_first.symm))

/-- operator new adds a temporary block. -/
theorem VerifyStage.create
    (h : VerifyStage H S base start R mine (k + 1) u.mem vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite R.sp g back v → v.regs 10 ≠ 0 →
      H.Keeps (spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows'
        ((v.regs 10, n) :: temp) → Served p lib post v) : Served p lib post u :=
  VerifyStage.createLarge (by rw [units_one limit]; exact h) fixed above call even count pos
    (limit.trans (by decide)) next

/-- The first temporary block is apart from the others. -/
theorem VerifyStage.firstApart {b c : Word × Nat}
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' (b :: temp))
    (mem : c ∈ temp) : Apart b c := by
  have pairs := (h.state.perm temporary_first).work.apart
  exact (List.pairwise_cons.mp pairs).1 c (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ mem)))

/-- Changes in a temporary block keep the stacks and the variables. -/
theorem VerifyStage.filled {b : Word × Nat}
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals) (mem : b ∈ temp)
    (keep : Changes [b] m heap) :
    VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows' temp := by
  have own : ∀ r ∈ [b], ∃ c ∈ temp, Part r c := List.forall_mem_singleton.mpr ⟨_, mem, .refl⟩
  have own' : ∀ r ∈ [b], ∃ c ∈ verifyBlocks out cap rows out' cap' rows' temp, Part r c :=
    List.forall_mem_singleton.mpr
      ⟨_, List.mem_append_right _ (List.mem_append_right _ mem), .refl⟩
  have keep' : Changes ([b] ++ spots R.sp []) m heap := by simpa [spots] using keep
  have keeps : H.Keeps ([b] ++ spots R.sp []) m heap :=
    .changes keep' (by
      simpa [spots] using h.state.owned (List.mem_append_right _ (List.mem_append_right _ mem)))
  exact h.resume fixed keeps own (by simp) (by simp) (h.state.changes fixed keep' own' (by simp)
    (h.state.kept fixed keeps own' (by simp) fun o mem => (above o mem).2))

/-- Bytes in the frame or in a block survive steps elsewhere. -/
theorem VerifyStage.bytes
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R)
    (place : Part (a, n) (R.sp + 152#64, 28) ∨ (a, n) ∈ temp) (small : n < 2 ^ 64)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (away : ∀ r ∈ rs, Apart r (a, n))
    (gap : ∀ o ∈ os, SlotsApart o (152#64, 28))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) := by
  have value : (word n).toNat = n := X86.Counts.value small
  have listed (mem : (a, n) ∈ temp) :
      (a, n) ∈ verifyBlocks out cap rows out' cap' rows' temp :=
    List.mem_append_right _ (List.mem_append_right _ mem)
  refine keep.argument ?_ ?_
  · rw [value]
    refine h.work.owned (r := (a, n)) ?_
    rcases place with part | mem
    · exact ⟨S, List.mem_cons_self, part.trans (fixed.slot 152#64 28 (by decide))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (listed mem)), .refl⟩
  · rw [value]
    refine Clear.apart (r := (a, n)) fun r mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact away r mem
    · rcases place with part | mem'
      · exact (spots_apart (os := os) (fun o mem z mem' => by
          obtain rfl := List.mem_singleton.mp mem'
          exact gap o mem) r mem _ (List.mem_singleton_self _)).mono_right part
      · exact h.away ((R.slots fit r mem).trans fixed.frame.inside) _ (listed mem')

/-- Stores to the frame keep them too. -/
theorem VerifyStage.bytesStored
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R)
    (place : Part (a, n) (R.sp + 152#64, 28) ∨ (a, n) ∈ temp) (small : n < 2 ^ 64)
    (keep : Changes (spots R.sp os) m heap) (gap : ∀ o ∈ os, SlotsApart o (152#64, 28))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) :=
  h.bytes (rs := []) fixed place small (.changes keep (fixed.frame.owned h.work fit)) (by simp) gap
    fit

/-- The place of the redeem script is still known if there are more blocks. -/
theorem heldTemp (short : l ≤ 28 → dst = R.sp + 152#64)
    (sub : ∀ b ∈ heldBlocks dst l, b ∈ temp) :
    Part (dst, l) (R.sp + 152#64, 28) ∨ (dst, l) ∈ temp :=
  (heldPlace short).imp id (sub _)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
