import BtcLean.Impl.ISA.X86.ExecuteNopAdvance

/-!
  # A bounded sequence of linked x86-64 OP_NOP handlers

  At each successful tokenizer return, the same transition counts
  the operation, runs its handler and checks the total stack depth.
  If another OP_NOP follows, the loop returns to Step and Next.

  Checked claims:
  * Any nonempty suffix of OP_NOPs within the remaining budget of
    201 counted operations reaches the final stack check.
  * The stack item and bytes outside the stack and engine survive.
  * At the end of the script the next call is DropN with a zero
    count, after Step advances the opcode index to the script length.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}
  {n k : Nat}

/-- Each remaining OP_NOP contributes one counted operation. The
last one reaches Step's completion check with the original nil slice. -/
theorem NopToken.loop (req : NopToken live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main)
    (suffix : ∀ i (_lo : k + 1 < i) (hi : i < pk.length), pk[i] = 97)
    (length : pk.length = n + 1) (more : k < n) (bound : n ≤ 201) :
    CheckedArrives p t (NopChecked live m old fs vm main (r 5) ra (r 14) (r 0) pk n) := by
  induction distance : n - k using Nat.strong_induction_on generalizing k t with
  | h d ih =>
    obtain ⟨initial, u, run, check⟩ :=
      req.run h env images ctx code free clear item regions (by omega)
    by_cases last : k + 1 = n
    · rw [last] at check
      exact ⟨initial, u, run, check⟩
    obtain ⟨_, v, next, token⟩ :=
      check.advance h env images ctx free clear item (by omega) (by omega)
        (suffix _ (by omega) (by omega))
    obtain ⟨_, w, path, done⟩ :=
      ih (n - (k + 1)) (by omega) token (fun i lo hi => suffix _ (by omega) hi)
        (by omega) rfl
    exact ⟨initial, w, run.trans (next.trans path), done⟩

variable {buf len capacity : Word}

/-- Starting just after the depth check, all remaining OP_NOPs are
counted without changing the stack slice or any external bytes. -/
theorem NopCheckedFor.loop
    (req : NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk 0 t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main)
    (suffix : ∀ i (_lo : 0 < i) (hi : i < pk.length), pk[i] = 97)
    (length : pk.length = n + 1) (bound : n ≤ 201) :
    ∃ u, CheckedTrace p t u ∧
      NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk n u ∧
      NopPreserved old vm t.mem u.mem := by
  suffices run : ∀ k, k ≤ n → ∃ u, CheckedTrace p t u ∧
      NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk k u ∧
      NopPreserved old vm t.mem u.mem from run n le_rfl
  intro k le
  induction k with
  | zero => exact ⟨t, .refl, req, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u, prefixRun, ready, kept⟩ := ih (by omega)
    have next := ready.next (returnedFrame h).engine env images ctx free clear (by omega) (by omega)
    obtain ⟨_, v, back, token, same⟩ :=
      ready.advance h env ctx free clear item (by omega) (by omega)
        (suffix _ (by omega) (by omega)) next
    obtain ⟨_, w, step, checked, keep⟩ :=
      token.run h env images ctx code free clear item regions (by omega)
    refine ⟨w, prefixRun.trans (back.trans step), checked, ?_⟩
    intro a j stk obj
    exact (keep a j stk obj).trans ((same a j stk obj).trans (kept a j stk obj))

private theorem cursorWord {ptr : Word} (view : ScriptView heap (vm + 176) ptr pk n)
    (limit : n ≤ 10000) : readLE heap (vm + 204) 4 = word n := by
  have pos := congrArg (BitVec.ofInt 32) view.cursor
  rw [BitVec.add_assoc, signed32, BitVec.ofInt_toInt, BitVec.ofInt_natCast] at pos
  change (readLE heap (vm + 204) 4).truncate 32 = _ at pos
  rw [← Next.readFour, pos]
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.zeroExtend]
  omega

/-- Once all bytes are consumed, Step advances the opcode index
and calls DropN on the empty alternate stack. -/
theorem NopCheckedFor.drop
    (req : NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk n t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (length : pk.length = n + 1) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) (word (n + 1))) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, bp, thread, seg, lo, hi, ptr, data, idx, context, nil, view⟩ := req
  dsimp only at addr top bp thread seg lo hi ptr data idx context nil view ⊢
  subst pc tls
  have method := images.method.after data.2.2.2.2
  have size := view.size
  rw [BitVec.add_assoc, length] at size
  rw [← thread, word, BitVec.ofNat_add]
  exact terminalDone method.1 method.2.1 (engine.apart method.2.2.1)
    engine.1.2.1 engine.2.1 (region ctx.access.layout.write env.write)
    top bp lo hi ptr idx nil (cursorWord view (by omega)) size context.2.1 context.2.2.1

/-- Once all bytes are consumed, Step advances the opcode index
and calls DropN on the empty alternate stack. -/
theorem NopChecked.drop (req : NopChecked live m old fs vm main (r 5) ra (r 14) (r 0) pk n t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (length : pk.length = n + 1) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) (word (n + 1))) := by
  exact NopCheckedFor.drop req engine env images ctx length limit

end BtcLean.Impl.ISA.X86.Execute
