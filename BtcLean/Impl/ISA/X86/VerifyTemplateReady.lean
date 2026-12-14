import BtcLean.Impl.ISA.X86.VerifyTemplateCalls

/-!
  # Checking both template calls after a true stack item

  The verifier uses the same branches for any locking script that
  misses both templates. Each call must work in the memory reached
  after the verifier prepares its arguments.

  Checked claims:
  * Checked misses stay available across writes to the verifier frame.
  * Scripts of up to three bytes miss both templates.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

/-- The linked verifier and both checked template misses remain
available as long as writes stay inside the verifier frame. -/
structure TemplateReady (p : Permissions) (m : Memory) (base sp fs pk : Word) : Prop where
  /-- The verifier contains the call sites. -/
  text : TemplateText p m sp base verdictCode
  /-- The verifier can read its frame. -/
  read : UserSpan p.readable sp 2632
  /-- The verifier can write its frame. -/
  write : UserSpan p.writable sp 2632
  /-- The program vector is aligned for MOVAPS. -/
  aligned : sp.toNat % 16 = 0
  /-- With no witness match, the P2SH call returns false. -/
  p2sh : ∀ {heap} {r : Nat → Word} {f err}, Framed m heap sp 2632 → TemplateArgs sp err r →
    readLE heap (sp + 1928#64) 8 = pk → readLE heap (sp + 1880#64) 1 = 0 →
    CheckedArrives p ⟨base + 1465, r, f, heap, fs⟩ (fun t =>
      t.pc = base + 1491 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      t.regs 0 = 0 ∧ readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame heap t.mem sp)
  /-- The witness call returns false and continues to the enabled P2SH call. -/
  witness : ∀ {heap} {r : Nat → Word} {f err}, Framed m heap sp 2632 → TemplateArgs sp err r →
    readLE heap (sp + 1928#64) 8 = pk → (readLE heap (sp + 1896#64) 4).truncate 32 = 1 →
    CheckedArrives p ⟨base + 1791, r, f, heap, fs⟩ (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ TemplateFrame heap t.mem sp)

variable {p : Permissions} {m heap : Memory} {base sp fs pk : Word}

/-- Later writes to the verifier frame preserve both template checks. -/
theorem TemplateReady.after (h : TemplateReady p m base sp fs pk)
    (frame : Framed m heap sp 2632) : TemplateReady p heap base sp fs pk := by
  refine ⟨h.text.after frame, h.read, h.write, h.aligned, ?_, ?_⟩
  · intro out r f err next
    exact h.p2sh (fun a n gap => (next a n gap).trans (frame a n gap))
  intro out r f err next
  exact h.witness (fun a n gap => (next a n gap).trans (frame a n gap))

/-- Short scripts meet the verifier's requirements for both misses. -/
theorem TemplateEnv.ready (env : TemplateEnv p m base sp fs pk) :
    TemplateReady p m base sp fs pk :=
  ⟨env.text, env.read, env.write, env.aligned, fun frame => callP2SH (env.after frame),
    fun frame => callWitness (env.after frame)⟩

end BtcLean.Impl.ISA.X86.Verify
