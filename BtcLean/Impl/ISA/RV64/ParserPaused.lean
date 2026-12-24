import BtcLean.Impl.ISA.RV64.ParserSlots

/-!
  # The RV64 signature parser between two calls

  The parser makes four calls. Between any two of them the same facts hold.

  Checked claims:
  * A call keeps the frame and the inputs.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure keyParses signatureParses)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm up : Word} {flags : Script.Flags} {q : Args} {sig key : List UInt8} {method : UInt8}
  {m heap : Memory} {spent more k d n keyLen sigLen : Nat} {s t : State}

/-- The state between two calls of the parser. -/
structure Paused (p : Permissions) (H : GoHeap) (V : Service) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (q : Args) (sig key : List UInt8) (method : UInt8) (spent : Nat)
    (m heap : Memory) : Prop where
  /-- The inputs. -/
  inputs : Inputs p H V a thread vm flags q sig key heap
  /-- The frame. -/
  slots : Slots a vm q key.length sig.length method (readLE m (a.sp + 80) 8) heap
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m heap

/-- A call keeps the frame and the inputs. -/
theorem Paused.after {out : Memory}
    (paused : Paused p H V a thread vm flags q sig key method spent m heap)
    (place : Place p H a thread vm) (step : a.Step H more heap out) (keeps : Keeps a heap out) :
    Paused p H V a thread vm flags q sig key method (spent + more) m out :=
  ⟨paused.inputs.after place step, paused.slots.after keeps, paused.step.trans step⟩

end BtcLean.Impl.ISA.RV64.SigParse
