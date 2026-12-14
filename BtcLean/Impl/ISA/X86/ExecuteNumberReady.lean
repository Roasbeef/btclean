import BtcLean.Impl.ISA.X86.ExecuteNumberHead
import BtcLean.Impl.ISA.X86.ExecutePositiveData
import BtcLean.Impl.ISA.X86.ExecuteNopLoop

/-!
  # The x86-64 stack check after a positive constant

  The first opcode advances the tokenizer. As a small constant it
  leaves the operation count at zero. The push returns a new payload
  whose address lies outside the reader and engine frames.

  Checked claims:
  * Step reaches its cursor comparison with a singleton stack, the
    correct first unread position and a readable number byte.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra buf : Word} {s t : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat} {tail : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

private theorem Numbered.initial
    (result : Numbered p protect s.mem old vm main (r 5) ra buf op n heap)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main) :
    NopContextAt heap vm 0 := by
  have data := returnedFrame h
  simp (disch := decide) only [NopContextAt, result.original regions h clear frame,
    data.bytes.read, completed, txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer,
    tokenFields, stacksModel, mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self,
    NewEngine.fields, DisjointRead.read_field, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    Scan.read_eight]
  simp [readLE]

/-- The positive push passes the depth check with one live payload,
no counted operations and a cursor just after the first byte. -/
theorem AfterPositive.ready
    (req : AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: tail))
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = word (op :: tail).length) :
    CheckedArrives p t (fun u =>
      NopCheckedFor buf 1 9 live m old fs vm main (r 5) ra (r 14) (r 0) (op :: tail) 0 u ∧
        Payload p old vm buf n u.mem) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, result, header, slice, byte, kept⟩ := req
  dsimp only at addr top base thread seg lo hi nil result header slice byte kept
  subst pc tls
  have data := returnedFrame h
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨plain, idx, alt, _⟩ := result.counts regions h clear frame
  have saved := result.saved regions clear item
  obtain ⟨initial, u, run, ready, stack, bp, g, segment, l, high, receiver, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1
      (region ctx.access.layout.read env.read) data.engine.1.2.1 top nil saved.2.2.2.2.2.2.2
      one alt
  have ptr := (tokenMemory_first h clear ra op).1
  obtain ⟨cursor, len, err⟩ := tokenMemory_token h clear ra op
  have view : ScriptView out (vm + 176) (r 0) (op :: tail) 1 := by
    refine ⟨(result.engine regions h clear frame (by decide) (by decide)).trans ptr, ?_, ?_,
      ctx.afterBytes kept⟩
    · rw [BitVec.add_assoc]
      exact (result.engine regions h clear frame (by decide) (by decide)).trans (len.trans size)
    rw [BitVec.add_assoc]
    have pos := (result.engine regions h clear frame (by decide) (by decide)).trans cursor
    exact (congrArg signed32 pos).trans (by decide : signed32 1 = (1 : Nat))
  refine ⟨initial, u, run, ⟨ready, stack, bp.trans base, g.trans thread, segment,
    l.trans lo, high.trans hi, receiver, ?_⟩, ?_⟩
  · rw [same]
    exact ⟨⟨saved, plain, header, slice, kept⟩, idx, result.initial regions h clear frame,
      (result.engine regions h clear frame (by decide) (by decide)).trans err, view⟩
  rw [same]
  exact ⟨byte, result.1.access.1, (result.1.apart regions.stack).flip,
    (result.1.apart regions.engine).flip⟩

end BtcLean.Impl.ISA.X86.Execute
