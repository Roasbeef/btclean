import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.WireImages
import BtcLean.Impl.ISA.X86.WireNeeds
import BtcLean.Impl.ISA.X86.WireWrap

/-!
  # The code of WriteTxOut and WriteOutPoint on x86-64

  Both functions run the same instructions, so the same tactics prove their
  blocks.

  Checked claims:
  * Both functions are wrappers.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The jump for an empty pool is not taken if the low byte is not zero. -/
private theorem hit_test {x : Word} (some' : x.truncate 8 ≠ 0#8) :
    ¬((((x.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == (0 : Word)) = true := by
  bv_decide

/-- Runs the instructions that save the arguments. -/
local macro "wrap_enter" : tactic => `(tactic| (
  intro p H sp g row tab sink link depth I start s h code user run args
  obtain ⟨r0, r3, r6⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 160 152 32 [(160, 8, link)]
  go_spill user code k text 144 8
  go_step text run []
  go_spill user code k text 184 4
  go_step text run []
  go_spill user code k text 188 4
  go_step text run [r6]
  go_put user code k text 192 8 row rfl
  go_step text run [r3]
  go_put user code k text 176 8 sink rfl
  go_step text run [r0]
  go_put user code k text 168 8 tab rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, k⟩))

/-- Runs the instructions up to the request to the pool. -/
local macro "wrap_ask" cell:ident : tactic => `(tactic| (
  intro p H sp g row tab sink link depth I start s h code user deep run cell
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 63 1
  go_step text run []
  refine Kept.blank user k code 64 72 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  rw [$cell:ident]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  have chan : readLE _ btcdAMD64BinarySerializer 8 = readLE start btcdAMD64BinarySerializer 8 :=
    k.frame.read (cell.mono fun _ h => h.2)
  simp only [chan]
  go_spill user code k text 120 8
  go_step text run []
  refine Kept.blank user k code 128 136 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩))

/-- Runs the instructions for an empty pool. -/
local macro "wrap_miss" type:ident : tactic => `(tactic| (
  intro p H sp g row tab sink link depth I start s h code user deep run none
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [none]
  rw [ite_eq_left (by decide)]
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    $type, rfl, rfl⟩))

/-- Runs the instructions after the allocation. -/
local macro "wrap_made" : tactic => `(tactic| (
  intro p H sp g row tab sink link depth I start s h code run
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 168 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl⟩))

/-- Runs the instructions for a buffer from the pool. -/
local macro "wrap_hit" : tactic => `(tactic| (
  intro p H sp g row tab sink link depth I start s h code user run some' cap
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (sp + 136) 8 = 8 := cap
  go_step text run []
  rw [ite_eq_right (hit_test some')]
  go_step text 168 run [cap]
  exact ⟨k.get user 120 8 (by decide), k.get user 136 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩))

/-- Runs the instructions that store the slice. -/
local macro "wrap_store" : tactic => `(tactic| (
  intro p H sp g b row tab sink link depth I start s h code user run r2 r11
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r11]
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_spill user code k text 120 8
  go_step text run []
  go_spill user code k text 128 8
  go_step text run []
  go_spill user code k text 136 8
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r11, k⟩))

/-- Runs the instructions that build the closure. -/
local macro "wrap_arm" cell:ident defer:ident : tactic => `(tactic| (
  intro p H sp g b row tab sink link depth I start s h code user run r2 r11 cell
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have chan : readLE s.mem btcdAMD64BinarySerializer 8 = readLE start btcdAMD64BinarySerializer 8 :=
    k.frame.read (cell.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  go_step text run []
  rw [$cell:ident, chan]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  go_put user code k text 80 8 _ $defer
  go_step text run []
  go_put user code k text 88 8 (readLE start btcdAMD64BinarySerializer 8) rfl
  go_step text run []
  go_put user code k text 104 8 8 rfl
  go_step text run [r11]
  go_put user code k text 112 8 8 rfl
  go_step text run [r2]
  go_put user code k text 96 8 b rfl
  go_step text run []
  go_put user code k text 144 8 (sp + word 80) rfl
  go_step text run []
  go_spill user code k text 63 1
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r11, k⟩))

/-- Runs the instructions up to the call of the inner function. -/
local macro "wrap_body" : tactic => `(tactic| (
  intro p H sp g b row link chan w depth I start s h code user deep run r2 r11
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 168 8 (w.tab), known% k 176 8 (w.sink), known% k 192 8 row, r2,
    r11]
  exact ⟨k.get user 168 8 (by decide), k.get user 176 8 (by decide), k.get user 184 4 (by decide),
    k.get user 188 4 (by decide), k.get user 192 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))

/-- Runs the instructions up to the deferred call. -/
local macro "wrap_settle" : tactic => `(tactic| (
  intro p H sp g b row tab sink link chan depth I start s user h code deep run ok
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  go_put user code k text 64 8 0 rfl
  go_step text run []
  go_spill user code k text 72 8
  go_step text run []
  go_spill user code k text 63 1
  have closure : readLE _ (sp + word 80) 8 = _ :=
    k.holds (80, 8, _) (by field_mem)
  go_step text run [known% k 144 8 (sp + word 80), closure]
  exact ⟨k.get user 144 8 (by decide), k.get user 80 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, k,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩))

/-- Runs the instructions from the deferred call to the return. -/
local macro "wrap_leave" : tactic => `(tactic| (
  intro p H sp g link depth I start s h code user canonical run
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 160#64) 8 = link := k.holds (160, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', known% k 64 8 0]
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide), k.get user 152 8 (by decide),
    k.get user 160 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩))

/-- The instructions name the channel by its distance. -/
private theorem output_cell :
    btcdAMD64WriteTxOutBase + 8737528#64 = btcdAMD64BinarySerializer := by decide

/-- The instructions name the element type of the slice by its distance. -/
private theorem output_type :
    btcdAMD64WriteTxOutBase + 2508608#64 = btcdAMD64ByteTypeBase := by decide

/-- The instructions name the deferred function by its distance. -/
private theorem output_defer :
    btcdAMD64WriteTxOutBase + 480#64 = btcdAMD64WriteTxOutDeferBase := by decide

/-- WriteTxOut is a wrapper of WriteTxOutBuf. -/
theorem output_blocks :
    Blocks btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut btcdAMD64WriteTxOutDeferBase
      btcdAMD64WriteTxOutBufBase := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wrap_enter
  · wrap_ask output_cell
  · wrap_miss output_type
  · wrap_made
  · wrap_hit
  · wrap_store
  · wrap_arm output_cell output_defer
  · wrap_body
  · wrap_settle
  · wrap_leave

/-- The instructions name the channel by its distance. -/
private theorem outpoint_cell :
    btcdAMD64WriteOutPointBase + 8740376#64 = btcdAMD64BinarySerializer := by decide

/-- The instructions name the element type of the slice by its distance. -/
private theorem outpoint_type :
    btcdAMD64WriteOutPointBase + 2511456#64 = btcdAMD64ByteTypeBase := by decide

/-- The instructions name the deferred function by its distance. -/
private theorem outpoint_defer :
    btcdAMD64WriteOutPointBase + 480#64 = btcdAMD64WriteOutPointDeferBase := by decide

/-- WriteOutPoint is a wrapper of writeOutPointBuf. -/
theorem outpoint_blocks :
    Blocks btcdAMD64WriteOutPointBase btcdAMD64WriteOutPoint btcdAMD64WriteOutPointDeferBase
      btcdAMD64WriteOutPointBufBase := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wrap_enter
  · wrap_ask outpoint_cell
  · wrap_miss outpoint_type
  · wrap_made
  · wrap_hit
  · wrap_store
  · wrap_arm outpoint_cell outpoint_defer
  · wrap_body
  · wrap_settle
  · wrap_leave

end BtcLean.Impl.ISA.X86.Wire.Wrap
