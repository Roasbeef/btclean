import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireWrap
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.WireImages

/-!
  # The code of WriteTxOut and WriteOutPoint on RV64

  Both functions run the same instructions, so the same tactics prove their
  blocks.

  Checked claims:
  * Both functions are wrappers.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The routine saves its arguments. -/
local macro "wrap_enter" : tactic => `(tactic| (
  intro p H S row tab sink link s h code run back r10 r11 r14
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 160 128 back
  rv_step text run []
  wire_lose code k text 152 8
  rv_step text run []
  wire_lose code k text 184 4
  rv_step text run []
  wire_lose code k text 188 4
  rv_step text run [r14]
  wire_put code k text 192 row rfl
  rv_step text run [r11]
  wire_put code k text 176 sink rfl
  rv_step text run [r10]
  wire_put code k text 168 tab rfl
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, k⟩))

/-- The routine asks the pool for a buffer. The header of the slice goes to the
offset 128. -/
local macro "wrap_ask " cellAt:ident : tactic => `(tactic| (
  intro p H S row tab sink link s h code jump run cell
  have ex := code.1
  have hop := jump.1
  have k := h
  have text := k.now code
  dsimp only at text ex hop
  refine from_pc run.pc ?_
  rv_step text run []
  wire_lose code k text 71 1
  rv_step text run []
  wire_lose code k text 72 8
  rv_step text run []
  wire_lose code k text 80 8
  rv_step text run []
  rw [$cellAt:term]
  have chan : readLE _ btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  simp only [chan]
  wire_lose code k text 128 8
  rv_step text run []
  wire_lose code k text 136 8
  rv_step text run []
  wire_lose code k text 144 8
  rv_step text run []
  have stub := k.now jump
  dsimp only at stub
  rv_step stub run []
  exact ⟨_, .refl, _, k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩))

/-- The pool had no buffer, so the routine allocates one. -/
local macro "wrap_miss " typeAt:ident : tactic => `(tactic| (
  intro p H S row tab sink link m s h code jump run none
  have ex := code.1
  have hop := jump.1
  have text := h.now code
  have stub := h.now jump
  dsimp only at text ex stub hop
  refine from_pc run.pc ?_
  rv_step text run [none]
  rw [ite_eq_left (by decide)]
  rv_step text run []
  rv_step stub run []
  exact ⟨_, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    $typeAt, rfl, rfl⟩))

/-- The routine uses the new slice. -/
local macro "wrap_made" : tactic => `(tactic| (
  intro p H S row tab sink link m s h code run
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 126 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩))

/-- The routine uses the slice from the pool. -/
local macro "wrap_hit" : tactic => `(tactic| (
  intro p H S row tab sink link m s h code run some_ cap
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (S.sp + 144) 8 = 8 := cap
  rv_step text run []
  rw [ite_eq_right (by simpa using some_)]
  rv_step text 126 run [cap]
  exact ⟨h.kept.load 128 (by decide) (by decide), h.kept.load 144 (by decide) (by decide), _,
    .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩))

/-- The routine stores the slice in its frame. -/
local macro "wrap_store" : tactic => `(tactic| (
  intro p H S b row tab sink link s h code run r5 r6
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r6]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  wire_lose code k text 128 8
  rv_step text run []
  wire_lose code k text 136 8
  rv_step text run []
  wire_lose code k text 144 8
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, rfl, k⟩))

/-- The routine defers the return of the buffer. -/
local macro "wrap_arm " cellAt:ident defer:ident deferAt:ident : tactic => `(tactic| (
  intro p H S b row tab sink link s h code run r5 r6 r16 cell
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  have chan : readLE s.mem btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [$cellAt:term, chan]
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  wire_put code k text 88 $defer $deferAt
  rv_step text run []
  wire_put code k text 96 (readLE S.start btcdRV64BinarySerializer 8) rfl
  rv_step text run [r16]
  wire_put code k text 112 8 rfl
  rv_step text run [r6]
  wire_put code k text 120 8 rfl
  rv_step text run [r5]
  wire_put code k text 104 b rfl
  rv_step text run []
  wire_put code k text 152 (S.sp + word 88) rfl
  rv_step text run []
  wire_lose code k text 71 1
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, r16, k⟩))

/-- The routine passes its own arguments and the buffer to WriteTxOutBuf. -/
local macro "wrap_body" : tactic => `(tactic| (
  intro p H S b row tab sink link chan m s h code run r5 r6 r16
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have k := h.kept
  rv_step text run [rv_known% k 168 8 tab, rv_known% k 176 8 sink, rv_known% k 192 8 row, r5,
    r6]
  exact ⟨k.load 168 (by decide) (by decide), k.load 176 (by decide) (by decide),
    k.get 184 4 (by decide) (by decide) (by decide) (by decide),
    k.get 188 4 (by decide) (by decide) (by decide) (by decide),
    k.load 192 (by decide) (by decide), _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl, r16, rfl⟩))

/-- The routine keeps the results of WriteTxOutBuf and runs the deferred
function. -/
local macro "wrap_settle " defer:ident : tactic => `(tactic| (
  intro p H S b row tab sink link chan s h code run ok
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [ok]
  wire_put code k text 72 0 rfl
  rv_step text run []
  wire_lose code k text 80 8
  rv_step text run []
  wire_lose code k text 71 1
  have k' := k.kept
  have closure : readLE _ (S.sp + word 88) 8 = $defer :=
    k'.holds (88, 8, _) (by field_mem)
  rv_step text run [rv_known% k' 152 8 (S.sp + word 88), closure]
  exact ⟨k'.load 152 (by decide) (by decide), k'.load 88 (by decide) (by decide), _, .refl, _, k,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩))

/-- The routine returns the error of WriteTxOutBuf. -/
local macro "wrap_leave" : tactic => `(tactic| (
  intro p H S link m s h code even run
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  have k := h.kept
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [back, rv_known% k 72 8 0, even]
  exact ⟨k.load 72 (by decide) (by decide), k.load 80 (by decide) (by decide), read,
    ⟨rfl, rfl, run.thread⟩, trivial, trivial⟩))

/-- The instructions name the channel by its distance. -/
private theorem output_cell : btcdRV64WriteTxOutBase + (70#64 + (8220672 + -102)) = btcdRV64BinarySerializer := by
  decide

/-- The arm that sends names the channel by its own distance. -/
private theorem output_send : btcdRV64WriteTxOutBase + (140#64 + (8220672 + -172)) =
    btcdRV64BinarySerializer := by
  decide

/-- The instructions name the element type of the slice by its distance. -/
private theorem output_type : btcdRV64WriteTxOutBase + (106#64 + (2105344 + 350)) =
    btcdRV64ByteTypeBase := by
  decide

/-- The instructions name the deferred function by its distance. -/
private theorem output_defer : btcdRV64WriteTxOutBase + 256#64 = btcdRV64WriteTxOutDeferBase := by
  decide

/-- WriteTxOut is a wrapper of WriteTxOutBuf. -/
theorem output_blocks : Blocks btcdRV64WriteTxOutBase btcdRV64WriteTxOut
    btcdRV64WriteTxOutDeferBase btcdRV64WriteTxOutBufBase := by
  refine ⟨by unfold btcdRV64WriteTxOutBase; bv_decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wrap_enter
  · wrap_ask output_cell
  · wrap_miss output_type
  · wrap_made
  · wrap_hit
  · wrap_store
  · wrap_arm output_send btcdRV64WriteTxOutDeferBase output_defer
  · wrap_body
  · wrap_settle btcdRV64WriteTxOutDeferBase
  · wrap_leave

/-- The receive names the channel by its distance. -/
private theorem outpoint_recv :
    btcdRV64WriteOutPointBase + 8222568#64 = btcdRV64BinarySerializer := by
  decide

/-- The closure names the channel by its distance. -/
private theorem outpoint_send :
    btcdRV64WriteOutPointBase + 8222568#64 = btcdRV64BinarySerializer := by
  decide

/-- The instructions name the element type of the slice by its distance. -/
private theorem outpoint_type : btcdRV64WriteOutPointBase + (106#64 + (2109440 + -1818)) =
    btcdRV64ByteTypeBase := by
  decide

/-- The instructions name the deferred function by its distance. -/
private theorem outpoint_defer : btcdRV64WriteOutPointBase + 256#64 =
    btcdRV64WriteOutPointDeferBase := by
  decide

/-- WriteOutPoint is a wrapper of writeOutPointBuf. -/
theorem outpoint_blocks : Blocks btcdRV64WriteOutPointBase btcdRV64WriteOutPoint
    btcdRV64WriteOutPointDeferBase btcdRV64WriteOutPointBufBase := by
  refine ⟨by unfold btcdRV64WriteOutPointBase; bv_decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wrap_enter
  · wrap_ask outpoint_recv
  · wrap_miss outpoint_type
  · wrap_made
  · wrap_hit
  · wrap_store
  · wrap_arm outpoint_send btcdRV64WriteOutPointDeferBase outpoint_defer
  · wrap_body
  · wrap_settle btcdRV64WriteOutPointDeferBase
  · wrap_leave

end BtcLean.Impl.ISA.RV64.Wire.Wrap
