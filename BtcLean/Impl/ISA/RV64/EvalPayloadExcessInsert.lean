import BtcLean.Impl.ISA.RV64.EvalPayloadExcessCapacity
import BtcLean.Impl.ISA.RV64.EvalPayloadExcessResult

/-!
  # The 1001st RV64 insertion

  Checked claims:
  * The new element remains live as the interpreter enters the size error.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- At depth 1000 the remaining 24 slots allow an ordinary
insertion. The error branch keeps the new item and advanced cursor. -/
theorem insert
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (h : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array 1024 buf cap cursor s)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word token.opcode.toNat)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) token.data)
    (fits : token.data.length ≤ cap) (depth : items.length = 1000)
    (parse : Script.Token.read op tail = some (token, rest))
    (member : token ∈ Script.Token.readAll program)
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length 1024 token.data.length s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ ptr t,
      Place p (retain live items buf cap) response base fn array array buf ptr
        items.length 1024 1024 token.data.length s t ∧
      t.pc = base + 5608 ∧ AtError p live base sp guard canary stop r m
        (items ++ [(ptr, token.data)]) array buf cap cursor t := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have top : rs 2 = sp := h.regs.1.1
  have stack : rs 9 = r 10 := h.regs.1.2.2.2.1
  have version := h.regs.2.1
  have active := h.regs.2.2.2.1
  have ready := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have root : Span (withRegion live buf cap) (rs 9) 24 := by
    rw [stack]
    exact setup.copy.copy.stackVec.1.mono (fun _ hx => .inl hx)
  have reader := ready.2.2
  have room : items.length < 1024 := by omega
  have layout := allowSpills setup.copy (h.spare setup depth.le room vec fits) reader top stack
  dsimp only at layout
  obtain ⟨alloc, bulk⟩ := h.spareHeap setup room member runtime
  obtain ⟨ptr, step, path, _, atCheck, result⟩ :=
    sparePush layout ok version active (by simpa only [top] using opcode) parse pos bound
      (by rw [top]; exact alloc.request) bulk
  rw [depth] at atCheck
  obtain ⟨u, run, loc, held, flag, last, alt, same⟩ :=
    checkDepth atCheck (path.mapped layout.image layout.exec layout.code) layout.exec
  have result : Spare.Result (during (retain live items buf cap) sp) rs array buf ptr
      items.length 1024 cap token.data heap u.mem := same.symm ▸ result
  rw [top] at path
  have frame := setup.copy.copy.frame
  have fresh := alloc.fresh (callerAligned setup.env.aligned) path
  have added := appendDuring result h.stack.contents.1 ready.1
    (frame.mono fun _ h => .inl h) root (by rw [stack]; exact setup.copy.copy.stackVec.2.2.2.2)
    pos ready.2.1 fresh
  have store := installed (by simp) (by simpa using room)
    (by simpa only [List.length_append, List.length_cons, List.length_nil, stack]
          using result.stack) added reader
  have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
    rw [← stack]
    exact fun _ _ span low away => result.kept _ _ (duringSpan (retainedSpan span) low)
      (away.storeField 8 8 (by decide))
  have saved := h.regs.held held flag
  rw [depth] at saved
  refine ⟨ptr, u, ⟨step, ?_, run⟩, loc,
    ⟨saved, h.frame.afterInsert setup.copy keep, store, by simp [depth], ?_,
      (Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur, ?_, alt, last⟩⟩
  · simp only [ite_eq_right room.ne, top, true_and]
    exact ⟨setup.copy.copy.write, path⟩
  · exact ⟨_, by simpa only [top] using result.reader.1⟩
  exact fun image ex span => run.mapped
    (path.mapped (h.images image ex span) ex
      (duringSpan (retainedSpan span) (writableApart setup.copy.copy.write ex.2))) ex.2

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
