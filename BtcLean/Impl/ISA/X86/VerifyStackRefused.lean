import BtcLean.Impl.ISA.X86.VerifySavedPairFailureRoute
import BtcLean.Impl.ISA.X86.VerifyStackAborted
import BtcLean.Impl.ISA.X86.VerifyStackAnswer

/-!
  # VerifyScript's answer to a refused signature encoding on x86-64

  The interpreter fails with both operands still on its stack. The verifier
  releases the saved stack and both operands and returns.

  Checked claims:
  * The verifier releases the saved stack and both operands.
  * The caller reads verdict zero and the DER error.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open Core.SequencePool (headers headers_nat Earlier)
open KeyHash (flagMemory flagRegisters)
open KeyHash.Backup (ReleaseFrame statusSlot)
open StackItems (Items restrictFresh mono)

variable {flags : Script.Flags} {sig tail signature : List UInt8} {op : UInt8}
  {token : Script.Token} {items last : Items} {m : Memory} {empty : Bool}
  {s c t w out result : State} {array p q : Word} {capacity next cap : Nat} {code : Word}

/-- After a failure the verifier releases both stacks and returns zero. -/
theorem Home.finishFailed (h : Home flags items empty out)
    (call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 (flagRegisters flags) 523
      (flagRegisters flags 6) 2304 s) (restore : GetOp.Restored s.regs out.regs)
    (no : out.regs 0 = 0) (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (stack : MainStack permissions live out.mem sp array capacity last)
    (written : readLE out.mem (registers 9) 4 = code) :
    ∃ result, Finished flags items array capacity last false code out result := by
  rw [show 0 + coreAMD64VerifyScriptBase = coreAMD64VerifyScriptBase from
    BitVec.zero_add _] at call
  have env := h.env
  have reported := KeyHash.Backup.reportWritten written
  have eq : region verdictCode 1216 43 = failureCode := by
    rw [verdictCode_eq, failureCode_eq]
    simp only [region, List.toList_toArray, List.drop_zero, List.drop_take, List.take_take]
    rfl
  have loaded := region_mapped h.tests.text.1 1216 43
  have exec := region_span h.tests.text.2.1 (by decide +kernel : 1216 + 43 ≤ verdictCode.size)
  rw [eq] at loaded exec
  have header := stack.header
  rw [show sp + 1984#64 = s.regs 7 from call.2.2.2.2.2.1.symm] at header
  obtain ⟨main, final⟩ : ∃ main, AtMain flags items array _ code false out main := by
    have copy := h.copy
    cases bit : flags.p2sh
    · rw [ite_eq_right (by simp [bit])] at copy
      obtain ⟨first, second, cap⟩ := copy
      rw [BitVec.add_assoc] at second cap
      obtain ⟨_, main, path, site, thread, leave, route⟩ :=
        routeFailure call h.pc h.tls restore no header reported env.code.1 env.code.2.1 loaded
          exec env.access env.write ⟨first, second, cap⟩
      exact ⟨main, h.direct bit path site thread leave route⟩
    rw [ite_eq_left bit] at copy
    obtain ⟨_, start, path, site, thread, leave, base, last, width, route⟩ :=
      routeSavedPairFailure (dst := backup) call h.pc h.tls restore no header reported
        env.code.1 env.code.2.1 loaded exec env.access env.write copy.header
    exact h.saved bit nonempty limit path site thread leave base last width route
  have env := final.frame.env
  rw [← final.frame.tls] at env
  obtain ⟨cap, contents⟩ := stack.routed final.route statusSlot (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  exact final.finish (finishStack env (fun _ good => good) (held (by decide)) final.pc
    final.frame.bounds cap stack.nonempty stack.fits stack.storage.2.2 stack.storage.2.1 contents
    (stackReleases (array := array) (count := capacity) last main))

/-- From the helper's refusal to the return of VerifyScript. -/
structure Refused (flags : Script.Flags) (items : Items) (signature key : List UInt8)
    (p q : Word) (next cap : Nat) (w result : State) : Prop where
  /-- The interpreter fails and the verifier releases both stacks. -/
  path : ∃ out, Failed cap w out ∧
    Finished flags items (headers next) next [(p, signature), (q, key)] false 23 out result

/-- A refused encoding gives verdict zero and the DER error. -/
theorem Lock.refuse
    (lock : Lock flags (op :: tail) capacity [(p, signature)]
      (flagMemory m empty sig (op :: tail)) s)
    (at' : Handled flags (op :: tail) token capacity [(p, signature)] next s c t)
    (small : (op :: tail).length ≤ 10000) (sized : Sized [(p, signature)])
    (parse : Script.Token.read op tail = some (token, [172]))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (early : Earlier live [(p, signature)]) (refused : Refusal c w) :
    ∃ result, Refused flags [(p, signature)] signature token.data p
      (Core.SequencePool.payload 1) next token.data.length w result := by
  have few := at'.most
  have place := headers_nat few
  obtain ⟨out, failed, restored⟩ := refused.abort lock at' small pos size
  have home := (failed.quiet refused lock at').home lock small parse pos sized (by simp)
    failed.pc failed.tls restored
  obtain ⟨_, _, _, _, _, dst, _⟩ := lock.call
  have stored := at'.point.storage
  have head := at'.point.head
  rw [dst] at head
  have both : Earlier live [(p, signature), (Core.SequencePool.payload 1, token.data)] :=
    early.append (by simp) (by omega)
  have reads (a : Word) (k : Nat) (lo : sp.toNat + 1848 ≤ a.toNat)
      (hi : a.toNat + k ≤ 0x4500000) : readLE out.mem a k = readLE c.mem a k := by
    have base : sp.toNat + 1848 ≤ 2 ^ 63 := by decide
    have one : (sp - 8).toNat + 8 = sp.toNat := by decide
    have two : (registers 9).toNat + 4 ≤ sp.toNat := by decide
    have three : (sp + 56).toNat = sp.toNat + 56 := by decide
    have four : (sp + 100).toNat = sp.toNat + 100 := by decide
    have five : (sp + 178).toNat = sp.toNat + 178 := by decide
    have low : helperLow.toNat + helperSize = sp.toNat := by decide
    rw [failed.reads a k (by omega) (separate (by omega) (by omega) (.inl (by omega))),
      refused.reads a k hi (separate (by omega) (by omega) (.inl (by omega)))
        (separate (by omega) (by omega) (.inl (by omega)))
        (separate (by omega) (by omega) (.inl (by omega)))
        (separate (by omega) (by omega) (.inl (by omega)))
        (separate (by omega) (by omega) (.inl (by omega)))]
  have top : sp.toNat + 1984 = (sp + 1984#64).toNat := by decide
  have low : sp.toNat + 2640 ≤ 0x4000000 := by decide
  have two : 2 ≤ next := stored.fits
  have stack : MainStack permissions live out.mem sp (headers next) next
      [(p, signature), (Core.SequencePool.payload 1, token.data)] := by
    refine ⟨by simp, stored.fits, head.after fun i hi => ?_,
      stored.stored.1.after (StackItems.headersOfReads fun i j bound => ?_) ?_,
      stored.stored.2.1.restrict moreLive,
      restrictFresh stored.stored.2.2 fun _ => mono moreLive⟩
    · change readLE out.mem (sp + 1984#64 + BitVec.ofNat 64 i) 8 =
        readLE c.mem (sp + 1984#64 + BitVec.ofNat 64 i) 8
      have loc : (sp + 1984#64 + BitVec.ofNat 64 i).toNat = sp.toNat + 1984 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact reads _ 8 (by omega) (by omega)
    · have fit : i + j ≤ 48 := bound
      change readLE out.mem (headers next + BitVec.ofNat 64 i) j =
        readLE c.mem (headers next + BitVec.ofNat 64 i) j
      have loc : (headers next + BitVec.ofNat 64 i).toNat = (headers next).toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact reads _ j (by omega) (by omega)
    refine (stored.stored.2.1.restrict moreLive).protectedReads fun a j span gap => ?_
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · rfl
    have most := both _ (span.2 (j - 1) (by omega))
    have wide := span.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at most
    have high : 0x4000000 ≤ a.toNat := by
      by_contra small
      have := gap a 1 (held (by omega)) 0 pos
      simp at this
    simp only [List.length_cons, List.length_nil] at most
    exact reads a j (by omega) (by omega)
  have status : readLE out.mem (registers 9) 4 = readLE w.mem (registers 9) 4 :=
    failed.reads _ _ (by decide) (separate (by decide) (by decide) (by decide))
  obtain ⟨result, done⟩ := home.finishFailed lock.call restored failed.failed (by simp)
    (by simp) stack rfl
  refine ⟨result, out, failed, done.path, done.pc, done.tls, done.regs, done.verdict, ?_⟩
  rw [done.status, status, refused.status]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
