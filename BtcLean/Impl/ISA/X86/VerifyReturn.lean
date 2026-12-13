import BtcLean.Impl.ISA.X86.VerifyReject

/-!
  # The shared x86-64 VerifyScript epilogue

  Cleanup skips both empty vectors. The saved canary matches the
  value read through FS, and the stack word above the saved frame
  supplies the return address.

  Checked claims:
  * The shared epilogue checks the canary and returns the low 32 bits of R12.
  * The linked cleanup restores the six callee-saved registers and
    the stack pointer and returns zero.
  * It preserves the caller's other bytes and the reported error.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {s : State} {r regs : Nat → Word} {m heap : Memory} {f : Flags}
  {base bias sp fs canary ret : Word}

/-- The caller's return address is readable and disjoint from the
verifier's stack and any error output. It is a canonical user PC. -/
def Link (p : Permissions) (m : Memory) (sp err ret : Word) : Prop :=
  UserSpan p.readable (sp + 2632#64) 8 ∧ Outside sp err (sp + 2632#64) 8 ∧
  readLE m (sp + 2632#64) 8 = ret ∧ ret.toNat < 2 ^ 47

/-- The return address survives all writes within the combined footprint. -/
theorem Link.after {err : Word} (h : Link p m sp err ret) (frame : Preserved sp err m heap) :
    Link p heap sp err ret :=
  ⟨h.1, h.2.1, (frame _ _ h.2.1).trans h.2.2.1, h.2.2.2⟩

/-- The verifier returns false, restores the caller and preserves all
other caller reads. A supplied error field contains SCRIPT_ERR_EVAL_FALSE. -/
def Rejected (r : Nat → Word) (m : Memory) (sp fs ret : Word) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 0 ∧
  Preserved sp (r 9) m t.mem ∧ (r 9 ≠ 0 → (readLE t.mem (r 9) 4).truncate 32 = 2)

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "norm " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The verifier checks its saved canary and returns the low 32 bits
of R12. The six saved registers and caller stack pointer are restored
and memory is unchanged. -/
theorem retire (mapped : Mapped base part m) (access : UserSpan p.readable sp 2632)
    (tls : UserSpan p.readable (fs + 40) 8) (v : readLE m (fs + 40) 8 = canary)
    (stack : r 4 = sp + 2632) (link : Link p m sp (r 9) ret)
    (saved : Saved m sp canary r) (bp : regs 5 = sp + 2624)
    (ex : UserSpan p.executable base part.size) :
    Returns p ⟨base + 836, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = ((regs 12).truncate 32).zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨s5, s15, s14, s13, s12, s3, copy⟩ := saved
  have exec : Need (some p) (fun p =>
    UserSpan p.executable base part.size) := Need.some.mpr ex
  change RunToRet (some p) _ _
  x86_block mapped
  norm bp
  refine ⟨Spend.xSlot access (by decide), tls, ?_⟩
  rw [copy, v, ite_eq_right (by simp)]
  x86_block mapped
  norm bp
  iterate 6 refine ⟨Spend.xSlot access (by decide), ?_⟩
  refine ⟨link.1, ?_⟩
  rw [link.2.2.1]
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte,
    s3, s5, s12, s13, s14, s15, stack, BitVec.add_assoc, BitVec.reduceAdd, and_true]
  exact link.2.2.2

set_option maxHeartbeats 1800000 in
-- Follow the final store, both vector checks, the canary and all pops through RET.
/-- Both empty vectors skip destruction. The verifier checks the TLS
canary, restores the caller and returns false with the requested error. -/
theorem cleanup (mapped : Mapped base part heap)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (tls : UserSpan p.readable (fs + 40) 8) (guard : Outside sp (r 9) (fs + 40) 8)
    (v : readLE heap (fs + 40) 8 = canary) (separate : Status p sp (r 9))
    (stack : r 4 = sp + 2632) (link : Link p heap sp (r 9) ret)
    (done : Failed base sp fs canary r m
      ⟨base + 632, regs, f, heap, fs⟩)
    (ex : UserSpan p.executable base part.size) :
    Returns p ⟨base + 632, regs, f, heap, fs⟩
      (Rejected r m sp fs ret) := by
  obtain ⟨_, _, bp, cap, stop, start, backup, end2, saved, keep, status⟩ := done
  dsimp only at bp cap stop start backup end2 saved keep status
  have exec : Need (some p) (fun p =>
    UserSpan p.executable base part.size) := Need.some.mpr ex
  change RunToRet (some p) _ _
  x86_block mapped
  norm bp
  rw [cap, backup]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have frame : Framed heap (storeLE 8 heap (sp + 1952#64) 0) sp 2568 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have now := frame.mapped (stackPrefix safe (by decide)) mapped
  x86_block now
  norm bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), end2, backup, ite_eq_left (by decide)]
  x86_block now
  rw [backup, ite_eq_left (by decide)]
  x86_block now
  rw [start, stop, ite_eq_left (by decide)]
  x86_block now
  rw [start, ite_eq_left (by decide)]
  have unchanged : Preserved sp (r 9) heap (storeLE 8 heap (sp + 1952#64) 0) :=
    Preserved.ofFrame frame (by decide)
  have exit {rs : Nat → Word} {fl : Flags} (rbp : rs 5 = sp + 2624) (no : rs 12 = 0) :
      Returns p ⟨base + 836, rs, fl, storeLE 8 heap (sp + 1952#64) 0, fs⟩
        (Rejected r m sp fs ret) := by
    obtain ⟨before, after, path, dec, step, dest, seg, restored, result, same⟩ :=
      retire (f := fl) now access tls ((unchanged _ _ guard).trans v)
        stack (link.after unchanged) (saved.after frame) rbp ex
    rw [no] at result
    refine ⟨before, after, path, dec, step, dest, seg, restored, result, ?_⟩
    rw [same]
    refine ⟨keep.trans unchanged, ?_⟩
    intro present
    rw [frame _ _ (stackPrefix (separate present).2.flip (by decide))]
    exact status present
  apply exit
  · exact bp
  · rfl

/-- From the successful second EvalScript return, VerifyScript
rejects the empty stack, reports failure and restores the caller. -/
theorem finish (ctx : Context p s.mem bias sp fs (r 9) canary)
    (stack : r 4 = sp + 2632) (link : Link p s.mem sp (r 9) ret)
    (done : Back (bias + coreAMD64VerifyScriptBase) sp fs canary r m 523 s) :
    Returns p s (Rejected r m sp fs ret) := by
  obtain ⟨_, ⟨pc, rs, fl, mem, seg⟩, path, dest, same, bp, cap, stop, start, backup,
      end2, saved, kept, error⟩ := reject ctx done
  dsimp only at dest same bp cap stop start backup end2 saved kept error
  subst pc seg
  apply Returns.prepend path
  have now := ctx.after path kept
  have failure : Failed (bias + coreAMD64VerifyScriptBase) sp fs canary r m
      ⟨bias + coreAMD64VerifyScriptBase + 632, rs, fl, mem, fs⟩ :=
    ⟨rfl, rfl, bp, cap, stop, start, backup, end2, saved,
      done.2.2.2.2.2.2.1.trans kept, error⟩
  exact cleanup now.text now.safe now.read now.write now.tls now.away now.value now.status
    stack (link.after kept) failure now.exec

end BtcLean.Impl.ISA.X86.Verify
