import BtcLean.Impl.ISA.RV64.ExecutePolicyLinks
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEncoding

/-!
  # The two encoding calls on the concrete RV64 stack

  Checked claims:
  * Only the selected method’s actual masks need to be clear.
  * The checker spills leave the value parser's saved link intact.
  * The zero engine flags suffice for a checked nil return at either site.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- Each encoding checker reserves 48 bytes below the value parser. -/
def policySP : Word := encodingSP - 48

/-- The 72-byte span includes the argument spill above the checker
frame. The value parser's own link inside that span is untouched. -/
def PolicyFrame (before after : Memory) : Prop :=
  Framed before after policySP 72 ∧
  readLE after (encodingSP + 0) 8 = readLE before (encodingSP + 0) 8

/-- Two consecutive encoding checks protect the same reads. -/
theorem PolicyFrame.trans {final : Memory} (first : PolicyFrame m heap)
    (second : PolicyFrame heap final) : PolicyFrame m final :=
  ⟨fun a n gap => (second.1 a n gap).trans (first.1 a n gap), second.2.trans first.2⟩

/-- Both methods save the link and pointer on opposite sides
of the value parser's own saved link. -/
theorem policyFrame_spills {link ptr : Word} :
    PolicyFrame m (policySpills m policySP link ptr) := by
  unfold policySpills
  refine ⟨Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl)), ?_⟩
  rw [(separate (by decide) (by decide) (by decide)).read_store,
    (separate (by decide) (by decide) (by decide)).read_store]

/-- Every live input, script and code image survives both checks. -/
theorem PolicyFrame.kept (frame : PolicyFrame m heap) :
    Core.Heap.Preserved live old 296 m heap :=
  fun _ _ span gap => frame.1 _ _ (outside (by decide) (by decide) span gap)

/-- The checked nil return uses the actual entry link and thread
and retains the two concrete spills. -/
def CheckedPolicy (s t : State) : Prop :=
  Returns permissions s (· = t) ∧
  PolicyBack (policySpills s.mem policySP (s.regs 1) (s.regs 11))
    policySP (s.regs 1) (s.regs 27) t

/-- The checked return preserves the value parser's link and all
reads outside the two helper frames. -/
theorem CheckedPolicy.frame (run : CheckedPolicy s t) : PolicyFrame s.mem t.mem := by
  rw [run.2.2.2.2.1]
  exact policyFrame_spills

/-- Clearing the tested bits on the concrete engine selects a checked nil
return from the reached signature or key encoding helper. -/
theorem checkedPolicyWith {bits : Word} {base : Word} {bytes : Array (BitVec 8)}
    (site : PolicySite base bytes) (pc : s.pc = base)
    (code : Loaded live old s.mem base bytes (TextAccess permissions base bytes.size))
    (top : s.regs 2 = encodingSP) (thread : s.regs 27 = 0x6000)
    (guard : readLE s.mem (0x6000 + 16) 8 = 0x7000)
    (engine : s.regs 10 = window 0) (flags : readLE s.mem (s.regs 10 + 0) 4 = bits)
    (skip : PolicySkip base bits)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) :
    ∃ t, CheckedPolicy s t := by
  obtain ⟨before, after, trace, decoded, step, back⟩ :=
    site.returnsWith (bits := bits) (sp := policySP) pc code.1 code.2.1
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, guard]; decide)
      (by rw [engine]; exact ⟨by decide, readable (by decide)⟩)
      (by simpa using flags)
      (by rw [engine]; exact separate (by decide) (by decide) (by decide))
      skip even ⟨by decide, readable (by decide)⟩
  exact ⟨after, ⟨before, after, trace, decoded, step, rfl⟩, back⟩

/-- The zero word selects a checked nil return from either encoding method. -/
theorem checkedPolicy {base : Word} {bytes : Array (BitVec 8)}
    (site : PolicySite base bytes) (pc : s.pc = base)
    (code : Loaded live old s.mem base bytes (TextAccess permissions base bytes.size))
    (top : s.regs 2 = encodingSP) (thread : s.regs 27 = 0x6000)
    (guard : readLE s.mem (0x6000 + 16) 8 = 0x7000)
    (engine : s.regs 10 = window 0) (flags : readLE s.mem (s.regs 10 + 0) 4 = 0)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) :
    ∃ t, CheckedPolicy s t :=
  checkedPolicyWith site pc code top thread guard engine flags
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ even

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
