import BtcLean.Impl.ISA.X86.EvalCheckSigEnter
import BtcLean.Impl.ISA.X86.EvalCheckSigAppend

/-!
  # Reaching the linked x86-64 signature script builder

  The same checked path that copies each inline script byte passes the
  original vector to the signature builder. All writes before its entry
  are either to the local frame or the nested return link.

  Checked claims:
  * The copied 25-byte range agrees with its original source.
  * The call to CScript::operator<< keeps the CHECKSIG callee saves.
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

/-- The local copy is complete and the linked builder has just
received its destination and original signature vector. -/
structure BuilderAt (sp data : Word) (s t : State) : Prop where
  /-- The helper reaches the pinned signature builder. -/
  pc : t.pc = coreAMD64BuildSignatureScriptBase
  /-- The segment base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The pushed link is immediately below the frame. -/
  top : t.regs 4 = sp - 8
  /-- The builder takes the blank object and signature vector. -/
  args : t.regs 7 = sp + 80 ∧ t.regs 6 = s.regs 5
  /-- Both vectors, flags, error, result and version survive. -/
  regs : t.regs 5 = s.regs 5 ∧ t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧
    t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15 ∧ t.regs 3 = 0
  /-- Only the 25 script bytes change before the new object and its link. -/
  stores : ∃ heap, Framed s.mem heap (sp + 48) 25 ∧
    (∀ i, i < 25 → heap (sp + 48 + word i) = s.mem (data + word i)) ∧
    t.mem = atBuilder heap sp

/-- The measured byte loop reaches the actual builder call. -/
theorem transfer (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig s.mem)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (pc : s.pc = coreAMD64EvalCheckSigBase + 469)
    (rsp : s.regs 4 = sp) (legacy : s.regs 3 = 0)
    (src : s.regs 6 = data) (endPtr : s.regs 1 = data + 25) (dst : s.regs 0 = sp + 48)
    (read : UserSpan p.readable data 25) (write : UserSpan p.writable sp 184)
    (link : UserSpan p.writable (sp - 8) 8) (apart : DisjointRead sp 184 data 25)
    (low : (sp + 80).toNat % 16 = 0) (high : (sp + 96).toNat % 16 = 0) :
    ∃ t, CheckedTrace p s t ∧ BuilderAt sp data s t := by
  obtain ⟨_, u, start, begin, tls, mem, top, bp, a, b, c, d, e, first, dest, i, len⟩ :=
    beginBytes (fs := s.fsBase) (f := s.flags) code ex src endPtr
  rw [← pc] at start
  have path : CheckedTrace p s u := start
  obtain ⟨v, loop, finish, fs, frame, old, f, g, h, j, zero, _, _, _, _, keep, bytes⟩ :=
    copyBytes (n := 25) (by decide) (preserve path code ex) ex begin first (dest.trans dst)
      i len read (write.field 48 25 (by decide)) (apart.storeField 48 25 (by decide))
  have exit : v.pc = coreAMD64EvalCheckSigBase + 504 := finish
  obtain ⟨_, t, trace, target, segment, store, sp', x, y, z, report, result, ver, obj, arg⟩ :=
    callBuilder (fs := v.fsBase) (f := v.flags) (preserve (path.trans loop) code ex) ex
      (frame.trans (top.trans rsp)) write link (zero.trans (e.trans legacy)) low high
  rw [← exit] at trace
  rw [mem] at keep bytes
  exact ⟨t, (path.trans loop).trans trace, target, segment.trans (fs.trans tls), sp',
    ⟨obj, arg.trans (old.trans bp)⟩, ⟨x.trans (old.trans bp), y.trans (f.trans a),
      z.trans (g.trans b), report.trans (h.trans c), result.trans (j.trans d), ver⟩,
    v.mem, keep, bytes, store⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
