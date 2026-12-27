import BtcLean.Impl.ISA.X86.NestedCode
import BtcLean.Impl.ISA.X86.ScriptHashAccepted
import BtcLean.Impl.ISA.X86.WitnessFound

/-!
  # The state during the nested witness branch on x86-64

  If the redeem script is a witness program, VerifyScript compares the
  unlocking script with a push of the redeem script and runs the program.
  This module describes the registers and the variables between two steps.

  Checked claims:
  * Steps in the frame, calls and storage requests keep the state.
  * The bytes in the frame or in a block survive steps elsewhere.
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
  {base start m heap : Memory} {fs out stop out' new dst pc pc' back a : Word} {R : VerifyCall}
  {mine temp more rs os slots : List (Word × Nat)} {k l n n' pl version cap cap' : Nat}
  {rows rows' : List StackRow} {vals news extra : List (Word × Nat × Word)}
  {g : Nat → Word} {u v : State} {post : State → Prop}

/-- The registers between two steps of the nested branch. -/
structure NestedSite (fs : Word) (R : VerifyCall) (out stop out' pc : Word) (v : State) :
    Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = R.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = R.sp + 752#64
  /-- The status pointer. -/
  err : v.regs 15 = R.err
  /-- The result so far is true. -/
  low : (v.regs 12).truncate 8 = 1#8
  /-- The script stack. -/
  stack : v.regs 13 = out
  /-- Its end. -/
  last : v.regs 3 = stop
  /-- The copy of the stack. -/
  copy : v.regs 14 = out'

/-- The registers without the stacks. -/
theorem NestedSite.site (h : NestedSite fs R out stop out' pc v) : VerifySite fs R pc v :=
  ⟨h.pc, h.tls, h.direction, h.top, h.frame, h.err⟩

/-- Steps that keep these registers keep the description. -/
theorem NestedSite.step (h : NestedSite fs R out stop out' pc u) (path : CheckedTrace p u v)
    (at_ : v.pc = pc') (tls : v.fsBase = fs) (kept : NestedKept u.regs v) :
    NestedSite fs R out stop out' pc' v where
  pc := at_
  tls := tls
  direction := path.direction.trans h.direction
  top := (kept 4 (by decide)).trans h.top
  frame := (kept 5 (by decide)).trans h.frame
  err := (kept 15 (by decide)).trans h.err
  low := lowByte_eq (kept 12 (by decide)) h.low
  stack := (kept 13 (by decide)).trans h.stack
  last := (kept 3 (by decide)).trans h.last
  copy := (kept 14 (by decide)).trans h.copy

/-- So do calls. -/
theorem NestedSite.returned (h : NestedSite fs R out stop out' pc u)
    (site : CallSite R.sp fs u.regs back v) : NestedSite fs R out stop out' back v := by
  obtain ⟨pcV, topV, keptV, tlsV, dfV⟩ := site
  rw [calleeSaved_all] at keptV
  obtain ⟨v3, v5, v12, v13, v14, v15⟩ := keptV
  exact ⟨pcV, tlsV, dfV, topV, v5.trans h.frame, v15.trans h.err, lowByte_eq v12 h.low,
    v13.trans h.stack, v3.trans h.last, v14.trans h.copy⟩

/-- The variables that the branch needs to the end. The version and the
bounds of the program come from IsWitnessProgram. -/
def nestCells (R : VerifyCall) (dst : Word) (l version : Nat) (new : Word) (pl : Nat) (a : Word)
    (cap : Nat) : List (Word × Nat × Word) :=
  (108#64, 4, word version) :: (176#64, 8, new) :: (184#64, 8, new + word pl) ::
    (192#64, 8, new + word pl) :: (16#64, 8, R.sp + 176#64) :: (268#64, 4, heldSize l) ::
    ((if l ≤ 28 then [] else [(240#64, 8, dst)]) ++ (40#64, 8, a + word (24 * cap)) :: R.cells)

/-- All slots that these variables can have. -/
def nestSlots : List (Word × Nat) :=
  [(108#64, 4), (176#64, 8), (184#64, 8), (192#64, 8), (16#64, 8), (268#64, 4), (240#64, 8),
    (40#64, 8), (696#64, 8), (712#64, 8), (720#64, 8), (728#64, 8), (736#64, 8), (744#64, 8),
    (752#64, 8), (760#64, 8), (48#64, 8), (64#64, 8), (72#64, 8), (80#64, 8), (88#64, 4)]

/-- The variables have no others. -/
theorem nestSlots_all :
    ∀ z ∈ cellSlots (nestCells R dst l version new pl a cap), z ∈ nestSlots := by
  have split_ : cellSlots (nestCells R dst l version new pl a cap) = (108#64, 4) ::
      (176#64, 8) :: (184#64, 8) :: (192#64, 8) :: (16#64, 8) :: (268#64, 4) ::
      (cellSlots (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++
        (40#64, 8) :: cellSlots R.cells) := by
    simp [nestCells, cellSlots]
  rw [split_, cells_slots]
  split
  · dsimp only [cellSlots, List.map_nil, List.nil_append]
    decide
  · rw [show cellSlots [((240#64 : Word), 8, dst)] = [(240#64, 8)] from rfl]
    decide

/-- More variables of a step. -/
theorem nestMore (same : cellSlots extra = slots) :
    ∀ z ∈ cellSlots (extra ++ nestCells R dst l version new pl a cap),
      z ∈ slots ++ nestSlots := by
  intro z mem
  rw [cellSlots, List.map_append, List.mem_append] at mem
  exact List.mem_append.mpr (mem.imp (fun mem => same ▸ mem) (nestSlots_all z))

/-- They lie above the scratch space. -/
theorem nestAbove (slots : List (Word × Nat)) (same : cellSlots extra = slots)
    (above : ∀ z ∈ slots ++ nestSlots, SlotsApart (18446744073709547512#64, 4096) z ∧
      SlotsApart (18446744073709551608#64, 8) z ∧ (z.1 + 68560#64).toNat + z.2 ≤ 69328) :
    Above (extra ++ nestCells R dst l version new pl a cap) :=
  fun z mem => above z (nestMore same z mem)

/-- Stores to other slots replace the variables of the last step. -/
theorem VerifyStage.turn
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (keep : Changes (spots R.sp os) m heap)
    (slots : List (Word × Nat)) (same : cellSlots extra = slots)
    (sub : ∀ v ∈ extra ++ nestCells R dst l version new pl a n', v ∈ vals)
    (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots ++ (slots ++ nestSlots), SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) (cells : Cells heap R.sp news) :
    VerifyStage H S base start R mine k heap
      (news ++ (extra ++ nestCells R dst l version new pl a n')) out cap rows out' cap' rows'
      temp := by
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
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (call : Calling R.sp fs g m (HeapService.new).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite R.sp fs g back v → v.regs 0 ≠ 0 →
      H.Keeps (spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows'
        ((v.regs 0, n) :: temp) → Served p lib post v) : Served p lib post u :=
  h.state.createLarge fixed above call df user count pos limit fun v site some keep state =>
    next v site some keep (h.resume (rs := []) (os := scratchSlots) fixed keep (by simp)
      (by decide) (by decide) (state.perm temporary_first.symm))

/-- operator new adds a temporary block. -/
theorem VerifyStage.create
    (h : VerifyStage H S base start R mine (k + 1) u.mem vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (call : Calling R.sp fs g m (HeapService.new).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite R.sp fs g back v → v.regs 0 ≠ 0 →
      H.Keeps (spots R.sp scratchSlots) u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows'
        ((v.regs 0, n) :: temp) → Served p lib post v) : Served p lib post u :=
  VerifyStage.createLarge (by rw [units_one limit]; exact h) fixed above call df user count pos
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
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals) (mem : b ∈ temp)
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
    (h.state.kept fixed keeps own' (by simp) fun o mem => (above o mem).2.2))

/-- Bytes in the frame or in a block survive steps elsewhere. -/
theorem VerifyStage.bytes
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R)
    (place : Part (a, n) (R.sp + 240#64, 28) ∨ (a, n) ∈ temp) (small : n < 2 ^ 64)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (away : ∀ r ∈ rs, Apart r (a, n))
    (gap : ∀ o ∈ os, SlotsApart o (240#64, 28))
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) := by
  have value : (word n).toNat = n := Counts.value small
  have listed (mem : (a, n) ∈ temp) :
      (a, n) ∈ verifyBlocks out cap rows out' cap' rows' temp :=
    List.mem_append_right _ (List.mem_append_right _ mem)
  refine keep.argument ?_ ?_
  · rw [value]
    refine h.work.owned (r := (a, n)) ?_
    rcases place with part | mem
    · exact ⟨S, List.mem_cons_self, part.trans (fixed.slot 240#64 28 (by decide))⟩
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
    (fixed : VerifyFixed p H lib S base start fs R)
    (place : Part (a, n) (R.sp + 240#64, 28) ∨ (a, n) ∈ temp) (small : n < 2 ^ 64)
    (keep : Changes (spots R.sp os) m heap) (gap : ∀ o ∈ os, SlotsApart o (240#64, 28))
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) :=
  h.bytes (rs := []) fixed place small (.changes keep (fixed.frame.owned h.work fit)) (by simp) gap
    fit

/-- The place of the redeem script is still known if there are more blocks. -/
theorem heldTemp (short : l ≤ 28 → dst = R.sp + 240#64)
    (sub : ∀ b ∈ heldBlocks dst l, b ∈ temp) :
    Part (dst, l) (R.sp + 240#64, 28) ∨ (dst, l) ∈ temp :=
  (heldPlace short).imp id (sub _)

end BtcLean.Impl.ISA.X86.ScriptHash
