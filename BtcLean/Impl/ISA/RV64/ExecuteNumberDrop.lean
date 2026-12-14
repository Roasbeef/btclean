import BtcLean.Impl.ISA.RV64.ExecuteNumberCheck
import BtcLean.Impl.ISA.RV64.ExecuteNopDrop

/-!
  # The RV64 alternate stack drop after a number and NOPs

  The byte returned by the earlier allocation is outside the original
  live set. The NOP loop separately proves it survives every write.
  The runtime for DropN must preserve this byte as well.

  Checked claims:
  * The selected number and slice descriptor survive the entire
    bounded suffix in the actual reached heap.
  * After one error copy the linked DropN call returns to Step with
    the original saved calls and the positive item intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}
  {count : Nat} {tail : List UInt8}

private theorem nopAt {i : Nat} (lo : 0 < i)
    (hi : i < (op :: List.replicate count 97).length) :
    (op :: List.replicate count 97)[i] = 97 := by
  cases i with
  | zero => omega
  | succ i => simp

/-- From the first positive push the linked engine runs every NOP
and drops the empty alternate stack. The returned number is the
byte produced by PushInt before the loop. -/
theorem AfterPositive.numberDropped
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (op :: List.replicate count 97))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (size : r 11 = word (count + 1)) (limit : count ≤ 201) (free : StackClear live old)
    (drop : DropImages p live old m) (liveDrop : DropLive live during old vm main)
    (payload : Span during buf 1) (runtime : Runtime p respond during t) :
    ∃ u heap, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u ∧
      Dropped during heap (dropBase old) (r 27) u ∧
      PositiveData p live m old vm main ra buf n 1 u.mem := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  obtain ⟨v, run, same, first⟩ :=
    req.checked h env images ctx regions frame clear item (by rw [length, size])
  obtain ⟨w, path, last, memory⟩ :=
    first.loop h env images ctx code dispatch table free clear frame.caller item
      (fun _ lo hi => nopAt lo hi) length (by omega) limit
  have engine := (returnedFrame h).engine
  obtain ⟨x, trace, call⟩ := last.drop engine images length (by omega)
  obtain ⟨_, _, _, _, _, result, _, _, byte, _⟩ := req
  have storage := result.1
  have away := (storage.apart regions.engine).flip
  have current := first.2.2.2.2.1.index engine clear (itemEngine h) (word (0 + 1))
  obtain ⟨final, bytes⟩ := current.operand 0 (count - 0) engine clear item (itemEngine h)
    frame.caller free (storage.apart regions.stack).flip away
  rw [← memory] at final bytes
  obtain ⟨u, convert, dropped⟩ := call.run (run.trans (path.trans trace))
    final.2.2.2.2.2.2.2 env drop ctx free liveDrop.original liveDrop.link runtime
  obtain ⟨saved, plain, header, slice, _, _, _, kept⟩ :=
    last.2.2.2.2.1.dropped dropped engine liveDrop clear item (itemEngine h) free
  refine ⟨u, _, convert, dropped, saved, plain, header, slice, ?_, storage.access.1,
    (storage.apart regions.step).flip, away, kept⟩
  have original := bytes 0 (by decide)
  rw [show buf + word 0 = buf from BitVec.add_zero buf, same] at original
  exact (dropped.2.2.2.2.2.2.2 _ _ payload (regions.drop storage)).trans
    (original.trans (((away.storeField 160 8 (by decide)).read_store _ _).trans byte))

end BtcLean.Impl.ISA.RV64.Execute
