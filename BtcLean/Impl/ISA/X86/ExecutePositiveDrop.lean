import BtcLean.Impl.ISA.X86.ExecutePositiveState

/-!
  # The x86-64 DropN call after a positive push

  Step checks the depth, cursor and conditional stack before calling
  DropN on the empty alternate stack. The linked method returns
  error 28 through the conversion used on the OP_0 path.

  Checked claims:
  * The positive push reaches the zero-count alternate stack drop.
  * A single typed conversion suffices for its return to Step.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The positive item passes the depth limit, the cursor is at
the end of the locking script and Step calls DropN with count zero. -/
theorem AfterPositive.drop
    (req : AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = 1) :
    CheckedArrives p t (DropCall t.mem (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, result, header, _, _, kept⟩ := req
  dsimp only at addr top base thread seg lo hi nil result header kept ⊢
  subst pc tls
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨_, idx, alt, depth⟩ := result.counts regions h clear frame
  obtain ⟨_, _, _, _, _, _, _, saved⟩ := result.saved regions clear item
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, g, segment, l, u,
    receiver, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      data.engine.1.2.1 top nil saved one alt
  dsimp only at ready stack bp g segment l u receiver same
  subst pc heap tls
  obtain ⟨cursor, len, err⟩ := tokenMemory_token h clear ra op
  obtain ⟨_, v, path, done⟩ :=
    singleDone (f := fl) (fs := fs) method.1 method.2.1 (data.engine.apart method.2.2.1)
      data.engine.1.2.1 data.engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u.trans hi) receiver idx
      ((result.engine regions h clear frame (by decide) (by decide)).trans err)
      ((result.engine regions h clear frame (by decide) (by decide)).trans cursor)
      ((result.engine regions h clear frame (by decide) (by decide)).trans (len.trans size))
      depth alt
  rw [g, thread] at done
  exact ⟨initial, v, run.trans path, done⟩

/-- After the number push, DropN calls the linked conversion once
and returns the boxed error 28 to Step. -/
theorem AfterPositive.dropped
    (req : AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [op])
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440) (size : r 3 = 1)
    (free : StackClear live old)
    (drop : DropImages p live old m) (liveDrop : DropLive live during old vm main)
    (runtime : Runtime p respond during t) :
    ∃ u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t u ∧
      Dropped during (beforeDrop t.mem (child old) vm) (child old) fs (r 14) u := by
  obtain ⟨_, v, run, call⟩ := req.drop h env images ctx regions frame clear item size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, kept⟩ := req
  have keep := beforeDrop_kept kept free (fun _ _ alive => (returnedFrame h).engine.apart alive)
  exact call.run run keep env drop ctx free liveDrop.original liveDrop.link runtime

end BtcLean.Impl.ISA.X86.Execute
