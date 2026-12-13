import BtcLean.Impl.ISA.X86.VerifyEval

/-!
  # The x86-64 verifier's optional P2SH stack copy

  The input interpreter returns with an empty stack. With P2SH
  enabled the copy checks begin against end and skips allocation.
  Otherwise the verifier jumps directly to the second call setup.

  Checked claims:
  * The selected witness survives and the saved P2SH bit equals the input bit.
  * Both choices reach the same second call with empty vectors.
  * The linked calls both return successfully to the verifier.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {s : State} {r regs : Nat → Word} {m heap : Memory} {f : Flags}
  {base bias sp fs canary : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "norm " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped base part m) (safe : DisjointRead sp 2632 base part.size)
    (frame : Framed m heap sp 2568)
    (run : Mapped base part heap →
      Framed m heap sp 2568 → CheckedArrives p ⟨addr, regs, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, regs, f, heap, fs⟩ post :=
  run (frame.mapped (fun i hi => le_trans (by decide : 2568 ≤ 2632) (safe i hi)) mapped) frame

local macro "save " image:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

private theorem masked (v : BitVec 32) :
    (((v.zeroExtend 64 &&& 1).truncate 32).zeroExtend 64).truncate 32 = v &&& 1 := by
  bv_decide

/-- The verifier saves the low flag bit, keeps the witness pointer and
reaches the second setup with both vectors empty. -/
theorem copySaved (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : regs 4 = sp + 1856) (bp : regs 5 = sp + 2624)
    (err : regs 15 = r 9) (yes : regs 0 = 1)
    (inputs : Inputs m sp r) (headers : Stacks sp m)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 408 ∧ t.fsBase = fs ∧ Live sp (r 9) t.regs ∧
      Framed m t.mem sp 2568 ∧ Inputs t.mem sp r ∧ Stacks sp t.mem ∧
      readLE t.mem (sp + 1952#64) 8 = readLE m (sp + 1952#64) 8 ∧
      (readLE t.mem (sp + 1896#64) 4).truncate 32 = (r 1).truncate 32 &&& 1) := by
  have initial : Framed m m sp 2568 := fun _ _ _ => rfl
  have bound : 408 < part.size := by decide +kernel
  x86_block mapped
  norm top bp
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  norm top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  save mapped safe write
  norm top bp
  rename_i now frame
  split
  · refine ⟨(ex.2 408 bound).1, _, .refl, rfl, rfl, ⟨rfl, bp, err⟩, frame, ?_⟩
    dsimp only
    simp (disch := decide) only [Inputs, Stacks, DisjointRead.read_field]
    refine ⟨inputs, headers, trivial, ?_⟩
    rw [readLE_store32, inputs.2.2.2.1, masked]
  x86_block now
  norm top bp
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, headers.2.1, headers.2.2.1]
  save mapped safe write
  norm top bp
  save mapped safe write
  norm top bp
  rename_i current kept
  x86_block current
  norm top bp
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply resume mapped safe
  · exact Framed.write (by decide) kept
  intro tail written
  x86_block tail 408
  refine ⟨(ex.2 408 bound).1, _, .refl, rfl, rfl, ⟨rfl, bp, err⟩, written, ?_⟩
  dsimp only
  simp (disch := decide) only [Inputs, Stacks, DisjointRead.read_field, Scan.read_eight]
  obtain ⟨ptr, a, b, c, d, _, e⟩ := headers
  refine ⟨inputs, ⟨ptr, a, b, c, d, rfl, e⟩, trivial, ?_⟩
  rw [readLE_store32, inputs.2.2.2.1, masked]

/-- A successful first call leads to the second setup with both
vectors empty, independently of the P2SH bit. -/
theorem copy (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : regs 4 = sp + 1856) (bp : regs 5 = sp + 2624)
    (err : regs 15 = r 9) (yes : regs 0 = 1)
    (inputs : Inputs m sp r) (headers : Stacks sp m)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 408 ∧ t.fsBase = fs ∧ Live sp (r 9) t.regs ∧
      Framed m t.mem sp 2568 ∧ Inputs t.mem sp r ∧ Stacks sp t.mem) := by
  obtain ⟨valid, t, path, pc, seg, live, frame, args, stack, _⟩ :=
    copySaved (f := f) (fs := fs) mapped safe access write top bp err yes inputs headers ex
  exact ⟨valid, t, path, pc, seg, live, frame, args, stack⟩

/-- The linked verifier executes both interpreter calls with either
P2SH choice. It regains control at offset 523 with both vectors empty. -/
theorem both (ctx : Context p s.mem bias sp fs (r 9) canary)
    (pc : s.pc = bias + coreAMD64VerifyScriptBase + 163) (seg : s.fsBase = fs)
    (live : Live sp (r 9) s.regs) (saved : Saved s.mem sp canary r)
    (inputs : Inputs s.mem sp r) (sig : EmptyScript p s.mem sp (r 9) (r 7))
    (pk : EmptyScript p s.mem sp (r 9) (r 6)) :
    CheckedArrives p s (Back (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem 523) := by
  obtain ⟨canon, ⟨pc', rs, fl, mem, fs'⟩, firstRun, dest, same, top, bp, err, yes, keep,
      saved', inputs', headers⟩ := runSig ctx pc seg live saved inputs sig
  dsimp only at dest same top bp err yes keep saved' inputs' headers
  subst pc' fs'
  have now := ctx.after firstRun keep
  obtain ⟨_, t, bridge, next, seg', live', frame, args, stacks'⟩ :=
    copy (f := fl) (fs := fs) now.text ctx.safe ctx.read ctx.write top bp err yes
      inputs' headers ctx.exec
  have kept : Preserved sp (r 9) s.mem t.mem :=
    keep.trans (Preserved.ofFrame frame (by decide))
  have path := firstRun.trans bridge
  obtain ⟨_, u, final, loc, fsEq, stack, rbp, status, one, out, fields⟩ :=
    runPk (ctx.after path kept) next seg' live' (saved'.after frame) args stacks' (pk.after kept)
  exact ⟨canon, u, path.trans final, loc, fsEq, stack, rbp, status, one, kept.trans out, fields⟩

end BtcLean.Impl.ISA.X86.Verify
