import BtcLean.Impl.ISA.X86.Chain.TxReject

/-!
  # Inputs that a transaction may not have in Core on x86-64

  Checked claims:
  * The rejections for equal inputs, for an input without an output and for the script of a
    coinbase record the reason.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory}
  {r u : Nat → Word} {fs : Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The rejection of equal inputs. -/
theorem recorded_duplicate (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .duplicate r u m) :
    Leads p lib ⟨faultBase .duplicate, u, g, m, fs⟩
      (Reached (faultTail .duplicate) fs (TxFaultKnown p H .duplicate r m)) := by
  x_tx_fault .duplicate 25 26 168 0x81fbf7 0x81fc49 1465

set_option maxRecDepth 65536 in
/-- The rejection of an input without an output. -/
theorem recorded_null (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .null r u m) :
    Leads p lib ⟨faultBase .null, u, g, m, fs⟩
      (Reached (faultTail .null) fs (TxFaultKnown p H .null r m)) := by
  x_tx_fault .null 21 22 136 0x81fff4 0x820054 2250

set_option maxRecDepth 65536 in
/-- The rejection of a coinbase script. -/
theorem recorded_script (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (h : Rejecting p H .script r u m) :
    Leads p lib ⟨faultBase .script, u, g, m, fs⟩
      (Reached (faultTail .script) fs (TxFaultKnown p H .script r m)) := by
  x_tx_open .script 136
  have start : Texts (user p) H (txDesk .script r) 1 [] m m := .start (Since.refl.less (by decide))
  dsimp only [txDesk, faultSlot] at start
  x_run code'
  refine leads_pause (known := fun fin => Ready (user p) H (txDesk .script r) (r 6)
      (r 4 - 136#64) (r 4 - 104#64) 1 13 m fin ∧
      readLE fin (r 4 - 272#64) 8 = 0x81ff5a#64 ∧
      Linked p CoreBlockAMD64.image fin ∧ Later (user p) m fin) ⟨?_, by x_fact, by assumption,
      by assumption⟩ ?_
  · exact desk.short start fresh (by decide) (by region) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact)
  clear code' code later
  rintro fin ⟨ready, back, code, later⟩
  exact call _ _ _ _ _ code later ready (by decide) back (by rw [Canonical]; decide) (by x_fact)
    (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
