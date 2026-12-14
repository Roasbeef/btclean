import BtcLean.Impl.ISA.RV64.EvalCopyReady

/-!
  # RV64 stack copy resources for either script

  The stack header can already contain items when VerifyScript
  starts the second interpreter. The helper, guard cell and
  constant inputs have the same layout in both calls.

  Checked claims:
  * The initial empty-stack contract supplies all common resources.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open Numeric (LiveExit SeparateData ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap saved : Memory} {r regs : Nat → Word}
  {sp base guard canary data stop : Word}

/-- The caller supplies the copy resources independently of stack occupancy. -/
structure Site (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (base sp guard canary : Word) : Prop where
  /-- The stack header and interpreter frame are distinct live objects. -/
  reserved : LiveExit live base sp (r 10) (r 16)
  /-- The copy helper reuses the token reader's stack space. -/
  copy : StackCopy.Inputs p live m (arguments base sp (r 10))
    (base + -0x4b752) (sp + -112) guard canary
  /-- Initialization leaves the main stack alone. -/
  separate : Eval.Outside r (r 10) 24
  /-- The reciprocal lies outside the interpreter and output writes. -/
  inv : SeparateData r sp (base + -0x4b752 + 0x2f6bca#64) coreRV64InverseThree.size
  /-- The maximum element count lies outside the same writes. -/
  maximum : SeparateData r sp (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size
  /-- The allocator preserves the guard pointer. -/
  cell : Span live (base + 0x6bba48#64) 8
  /-- The allocator preserves the reciprocal for the later stack limit check. -/
  factor : Span live (base + 0x2ab478#64) coreRV64InverseThree.size

/-- An empty-stack entry supplies the common copy resources. -/
theorem Inputs.site (h : Inputs p live m r base sp guard canary) :
    Site p live m r base sp guard canary :=
  ⟨h.reserved, h.copy, h.separate, h.inv, h.maximum, h.cell, h.factor⟩

end BtcLean.Impl.ISA.RV64.Eval.Copy
