import BtcLean.Impl.ISA.X86.EvalCheckSigInline

/-!
  # The legacy path in x86-64 EvalChecksig

  The prologue saves registers below the caller link. The helper
  reads its checker, version and two pointers from the actual argument
  words and takes the legacy branch using this version.

  Checked claims:
  * The stack saves leave the four incoming arguments untouched.
  * The linked helper reaches +469 with the short script storage.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

open Scan (Framed)

/-- The stack saves only affect the helper frame. -/
theorem saveFrame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (prologue m sp r) sp 184 := by
  unfold prologue
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The helper has installed the saves, checker and guard and
initialized the local script at the start of the inline copy. -/
def localScript (m : Memory) (sp checker guard : Word) (r : Nat → Word) : Memory :=
  inlineMemory (activated (prologue m sp r) sp checker guard) sp

/-- The frame writes preserve the caller's actual arguments and script. -/
theorem localFrame (m : Memory) (sp checker guard : Word) (r : Nat → Word) :
    Framed m (localScript m sp checker guard r) sp 184 := by
  unfold localScript inlineMemory activated
  iterate 7 apply Framed.write (by decide)
  intro a n apart
  erw [(apart.storeField 120 8 (by decide)).read_store]
  have header : DisjointRead sp 8 a n := fun i hi => le_trans (by decide) (apart i hi)
  rw [header.read_store]
  exact saveFrame m sp r a n apart

/-- The same checked helper entry takes the inline branch on the
original zero version and 25-byte range. -/
theorem enterBase (code : Mapped base coreAMD64EvalCheckSig s.mem)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (pc : s.pc = base) (top : s.regs 4 = sp + 184) (zero : s.regs 9 = 0)
    (write : UserSpan p.writable sp 184) (read : UserSpan p.readable sp 224)
    (args : readLE s.mem (sp + 192) 8 = checker)
    (version : (readLE s.mem (sp + 200) 4).truncate 32 = 0)
    (status : readLE s.mem (sp + 208) 8 = err)
    (result : readLE s.mem (sp + 216) 8 = slot)
    (canary : readLE s.mem (s.fsBase + 40) 8 = guard)
    (access : UserSpan p.readable (s.fsBase + 40) 8)
    (apart : DisjointRead sp 184 (s.fsBase + 40) 8)
    (aligned : (sp + 48).toNat % 16 = 0)
    (first : s.regs 2 = data) (last : s.regs 1 = data + 25) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 469 ∧ t.fsBase = s.fsBase ∧
      t.mem = localScript s.mem sp checker guard s.regs ∧ t.regs 4 = sp ∧
      t.regs 5 = s.regs 7 ∧ t.regs 12 = s.regs 6 ∧ t.regs 13 = 0 ∧
      t.regs 14 = err ∧ t.regs 15 = slot ∧ t.regs 3 = 0 ∧
      t.regs 6 = data ∧ t.regs 1 = data + 25 ∧ t.regs 0 = sp + 48 := by
  obtain ⟨_, u, start, next, fs, heap, rsp, bp, key, flags, src, stop⟩ :=
    save (fs := s.fsBase) (f := s.flags) code ex top zero write
  rw [addZero, ← pc] at start
  have trace : CheckedTrace p s u := start
  have frame : Framed s.mem u.mem sp 184 := heap.symm ▸ saveFrame s.mem sp s.regs
  have keep (off : Word) (n : Nat) (lo : 184 ≤ off.toNat) (hi : off.toNat + n ≤ 224) :
      readLE u.mem (sp + off) n = readLE s.mem (sp + off) n := by
    apply frame
    intro i lt
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, v, branch, short, tls, mem, stack, saved, pub, policy, left, right,
    report, output, legacy⟩ :=
    loadBase (fs := u.fsBase) (f := u.flags) (guard := guard) (preserve trace code ex)
      ex rsp write read ((keep 192 8 (by decide) (by decide)).trans args)
      (by rw [keep _ _ (by decide) (by decide)]; exact version)
      ((keep 208 8 (by decide) (by decide)).trans status)
      ((keep 216 8 (by decide) (by decide)).trans result)
      (by rw [fs, frame _ _ apart]; exact canary) (fs.symm ▸ access)
      (by rw [fs]; exact fun i hi => le_trans (by decide) (apart i hi))
  rw [← next] at branch
  obtain ⟨_, t, run, endPC, segment, final, dest, a, b, c, d, e, g, x, y, z⟩ :=
    inlineCode (fs := v.fsBase) (f := v.flags) (preserve (trace.trans branch) code ex)
      ex stack write aligned legacy ((left.trans src).trans first) ((right.trans stop).trans last)
  rw [← short] at run
  refine ⟨t, (trace.trans branch).trans run, endPC, segment.trans (tls.trans fs), ?_, dest,
    a.trans (saved.trans bp), b.trans (pub.trans key), c.trans (policy.trans flags),
    d.trans report, e.trans output, g, x, y, z⟩
  rw [final, mem, heap]
  rfl

end BtcLean.Impl.ISA.X86.Eval.CheckSig
