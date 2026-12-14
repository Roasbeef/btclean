import SailExecuteExtension
import SailExecuteLimit
import SailExecuteReturnCall

/-!
  # The RV64 btcd stack-depth error images in Sail

  The last depth check needs two additional symbols. The jump through
  the trampoline executes in Sail. The call at the conversion entry
  uses the explicit Go runtime response.

  Checked claims:
  * Both additional images agree with Sail at all decodable halfwords.
  * The extended family has distinct fetch intervals.
  * The protected error path keeps every instruction image mapped.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

open Execute (DepthImages DepthLive)

/-- The error branch uses the same Execute images and the conversion call. -/
inductive DepthText : Word → Array (BitVec 8) → Prop where
  | run {a : Word} {code : Array (BitVec 8)} : ExecuteImages a code → DepthText a code
  | jump : DepthText btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
  | convert : DepthText btcdRV64ConvTBase btcdRV64ConvT

/-- All images of the push loop belong to the depth-error image family. -/
theorem depthExtends : ExecSubset DepthText := fun _ _ h => .run h

/-- Sail agrees with every halfword accepted by the local decoder on these images. -/
theorem depth_fetches (h : DepthText a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  cases h with
  | run h => exact execute_fetches h
  | jump => exact ⟨btcdRV64ConvTTrampoline.size / 2, by decide +kernel⟩
  | convert => exact ⟨btcdRV64ConvT.size / 2, by decide +kernel⟩

set_option maxHeartbeats 1200000 in
-- Compare each additional symbol against all eleven original intervals.
/-- Both conversion images have a gap from every original image and each other. -/
theorem depth_gap : Gapped DepthText := by
  intro a left b right ha hb
  cases ha <;> cases hb
  · exact execute_gap _ _ _ _ (by assumption) (by assumption)
  all_goals try cases ‹ExecuteImages _ _›
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

/-- Both conversion symbols are executable under the extended restriction. -/
theorem depth_images (box : DepthImages p live old m) :
    DepthImages (withinImages p DepthText) live old m :=
  ⟨⟨box.jump.1, member_access .jump box.jump.2.1, box.jump.2.2⟩,
    ⟨box.convert.1, member_access .convert box.convert.2.1, box.convert.2.2⟩, box.table⟩

/-- Execute, the depth-error stub and the conversion entry stay mapped
after any execution preserving the caller's protected inputs. -/
theorem depth_loaded
    (prev : Loaded p ExecuteImages heap) (box : DepthImages p live old m)
    (kept : Core.Heap.Preserved live old 296 m heap) : Loaded p DepthText heap := by
  intro a text h
  cases h with
  | run h => exact prev _ _ h
  | jump => exact ⟨box.jump.2.1, (box.jump.after kept).1, depth_fetches .jump⟩
  | convert => exact ⟨box.convert.2.1, (box.convert.after kept).1, depth_fetches .convert⟩

/-- The live set of the depth conversion protects every extended image. -/
theorem depth_safe {protect : Word → Prop}
    (prev : ∀ a code, ExecuteImages a code → Span protect a code.size)
    (box : DepthImages p live old m) (regions : DepthLive live protect old vm) :
    ∀ a code, DepthText a code → Span protect a code.size := by
  intro a text h
  cases h with
  | run h => exact prev _ _ h
  | jump => exact regions.outside _ _ box.jump.2.2.1 box.jump.2.2.2
  | convert => exact regions.outside _ _ box.convert.2.2.1 box.convert.2.2.2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depthExtends
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depth_fetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depth_gap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depth_images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depth_loaded
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.depth_safe

end BtcLean.Impl.ISA.RV64.SailCheck
