import BtcLean.Impl.ISA.X86.ExecuteNumberReady
import BtcLean.Impl.ISA.X86.ExecuteNopDrop
import BtcLean.Impl.ISA.X86.ExecutePositiveCondition

/-!
  # Keeping a positive item across the x86-64 OP_NOP loop

  Each Step stores the next index and charge, writes the tokenizer
  and uses the child stack. The allocated byte is separate from both
  the engine and this stack. The conversion helper then preserves
  that byte as part of its live set.

  Checked claims:
  * At most 201 OP_NOPs after the number leave the stack slice
    and encoded byte intact through the final condition call.
  * DropN receives count zero and makes one conversion request.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra buf : Word} {s t : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n count : Nat}

variable {during : Word → Prop}

/-- With the positive item already pushed, Step processes the
remaining OP_NOPs and calls the final condition with the same byte. -/
theorem AfterPositive.nops (limit : count ≤ 201)
    (req : AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: List.replicate count 97))
    (code : DispatchImages p live old m)
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (free : StackClear live old) (size : r 3 = word (count + 1))
    (drop : DropImages p live old m) (alive : DropLive live during old vm main)
    (byte : Span during buf 1) (runtime : Runtime p respond during t) :
    ∃ u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t u ∧
      AtCondition live m old fs vm main (r 5) ra (r 14) buf 1 9 u ∧
      Payload p old vm buf n u.mem := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  obtain ⟨_, u, beginStep, ready, payload⟩ :=
    req.ready h env images ctx regions frame clear item (by rw [length, size])
  obtain ⟨v, repeated, checked, same⟩ :=
    ready.loop h env images ctx code free clear item alive (by
      intro i lo hi
      cases i with
      | zero => omega
      | succ i => simp) length limit
  have engine := (returnedFrame h).engine
  obtain ⟨_, w, call, arrived⟩ :=
    checked.drop engine env images ctx length (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, data, _⟩ := checked
  obtain ⟨a, conversion, dropped, keep⟩ := arrived.afterItem
    (beginStep.trans (repeated.trans call)) data h env ctx drop alive free runtime
  have after := data.throughNopItem alive free clear item (itemEngine h)
    (fun _ _ region => engine.apart region) (fun _ _ span gap idx _ => keep _ _ span gap idx)
  have current : Payload p old vm buf n a.mem := by
    obtain ⟨value, access, stack, obj⟩ := payload
    have field := keep _ _ byte (fun i hi => le_trans (by decide) (stack i hi))
      (obj.storeField 160 8 (by decide))
    exact ⟨field.trans ((same _ _ stack obj).trans value), access, stack, obj⟩
  obtain ⟨_, b, run, _, last, done, mem⟩ := dropped.finish after h env images ctx clear
  obtain ⟨_, c, tail, check, out⟩ := done.check env images ctx clear item free
  refine ⟨c, conversion.append ((run.tail last).trans tail), check, ?_⟩
  rw [out, mem]
  exact current.check

end BtcLean.Impl.ISA.X86.Execute
