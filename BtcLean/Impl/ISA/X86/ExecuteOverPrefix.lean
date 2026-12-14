import BtcLean.Impl.ISA.X86.ExecuteNumberReady

/-!
  # Reaching btcd's 202nd OP_NOP on x86-64

  Step runs 201 OP_NOP handlers and reads the last token. The
  opcode count is still 201 at this point. Both possible initial
  stack items survive all intervening tokenizer and handler calls.

  Checked claims:
  * After OP_0 the empty slice reaches the last token with no
    additional runtime calls.
  * After OP_1 through OP_16 the one allocated number byte is
    still present at the last token.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m : Memory}
  {r : Nat → Word} {old fs vm pair script cap main alt ra buf len capacity : Word}
  {s t : State} {f : Flags} {respond : State → Option State}
  {op : UInt8} {n : Nat}

private theorem overPrefix
    (req : NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0)
      (op :: List.replicate 202 97) 0 t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: List.replicate 202 97))
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live during old vm main) :
    ∃ u, CheckedTrace p t u ∧ NopTokenFor buf len capacity live m old fs vm main
      (r 5) ra (r 14) (r 0) (op :: List.replicate 202 97) 201 u ∧
      NopPreserved old vm t.mem u.mem := by
  have length : (op :: List.replicate 202 97).length = 203 := by simp
  suffices run : ∀ k, k ≤ 201 → ∃ u, CheckedTrace p t u ∧
      NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0)
        (op :: List.replicate 202 97) k u ∧ NopPreserved old vm t.mem u.mem from run 201 le_rfl
  intro k bound
  induction k with
  | zero => exact ⟨t, .refl, req, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u, prefixRun, token, kept⟩ := ih (by omega)
    obtain ⟨_, v, step, checked, same⟩ :=
      token.run h env images ctx code free clear item regions (by omega)
    have next := checked.next (returnedFrame h).engine env images ctx free clear
      (by omega) (by omega)
    obtain ⟨_, w, back, ready, keep⟩ :=
      checked.advance h env ctx free clear item (by omega) (by omega)
        (by rw [List.getElem_cons_succ, List.getElem_replicate]) next
    refine ⟨w, prefixRun.trans (step.trans back), ready, ?_⟩
    intro a j stk obj
    exact (keep a j stk obj).trans ((same a j stk obj).trans (kept a j stk obj))

/-- OP_0 and 202 OP_NOPs reach the last OP_NOP token with the
empty slice still on the main stack and 201 operations charged. -/
theorem zeroOverPrefix
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (0 :: List.replicate 202 97))
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main)
    (size : r 3 = word 203) (ra : Word) :
    CheckedArrives p (invoke s ra) (NopToken live m old fs vm main (r 5) ra (r 14) (r 0)
      (0 :: List.replicate 202 97) 201) := by
  obtain ⟨initial, t, start, token⟩ :=
    firstNop ret env images ctx code stack free apart item (by simpa using size)
      (by simp) (by simp) rfl rfl ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, run, done, _⟩ := overPrefix token success env images ctx code free clear item regions
  exact ⟨initial, u, start.trans run, done⟩

/-- OP_1 through OP_16 and 202 OP_NOPs reach the last OP_NOP
token with 201 operations charged. The linked push allocates
one payload, whose value survives the intervening calls. -/
theorem numberOverPrefix
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: List.replicate 202 97))
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (item : DisjointRead main 24 (child old) 440)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = word 203) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (runtime : NumberRuntime p protect respond (numberBase old) fs (r 14) (invoke s ra))
    (alive : DropLive live during old vm main) :
    ∃ buf t, ViaNumber p protect respond (numberBase old) fs (r 14) buf (invoke s ra) t ∧
      NopTokenFor buf 1 9 live m old fs vm main (r 5) ra (r 14) (r 0)
        (op :: List.replicate 202 97) 201 t ∧ Payload p old vm buf n t.mem := by
  obtain ⟨buf, t, path, req⟩ := firstNumberHead ret env images ctx code push support elem
    stack free apart frame regions item room (by simpa using size) (by simp) lo hi opcode ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨_, u, beginStep, ready, payload⟩ :=
    req.ready h env images ctx regions frame clear item (by simpa using size)
  have next := ready.next (returnedFrame h).engine env images ctx free clear (by simp) (by simp)
  obtain ⟨_, v, back, token, same⟩ :=
    ready.advance h env ctx free clear item (by simp) (by simp) rfl next
  obtain ⟨w, run, done, keep⟩ := overPrefix token h env images ctx code free clear item alive
  refine ⟨buf, w, path.append (beginStep.trans (back.trans run)), done, ?_⟩
  obtain ⟨value, access, stk, obj⟩ := payload
  exact ⟨(keep _ _ stk obj).trans ((same _ _ stk obj).trans value), access, stk, obj⟩

end BtcLean.Impl.ISA.X86.Execute
