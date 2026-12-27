import BtcLean.Impl.ISA.RV64.TaprootBuildRun
import BtcLean.Impl.ISA.RV64.Tapscript
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The verify method of btcd's signature verifier for tapscript on RV64

  The method reads the kind of the verifier. Kind 3 is a tapscript verifier, and
  the method passes the same record to verifyTapscript. Kind 4 stands for a key of
  an unknown type, for which every signature is valid.

  Checked claims:
  * A tapscript verifier gets the verdict of verifyTapscript.
  * A key of an unknown type gives true.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- The address of the verify method. -/
abbrev dispatch : Word := btcdRV64SigVerifierVerifyBase

/-- The code of the verify method. -/
abbrev dispatchText : Word × Array (BitVec 8) := (dispatch, btcdRV64SigVerifierVerify)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr kind : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The parts of the stack that the method may change. -/
def dispatchArea : List (Nat × Nat) := [(0, 24), (32, 8)]

/-- The method reads the kind of the verifier. -/
theorem dispatchEnter (code : Linked p I start dispatchText)
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start start [(8, 8)] [] 0 s.mem)
    (deep : 24 ≤ D) (pc : s.pc = dispatch) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (at_ : s.regs 10 = ptr)
    (tag : Span (fun x => p.readable x ∧ I x) ptr 1) (kindAt : readLE start ptr 1 = kind)
    (known : kind = 3 ∨ kind = 4) :
    CheckedArrives p s fun u =>
      ReadyIn 40 dispatchArea p H (S - word 24) g (D - 24) I start start
        (if kind = 3 then dispatch + 98 else dispatch + 88) [(0, 8, link)] 0 u ∧
        u.regs 10 = ptr := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 24, D - 24, 40⟩ g I start start dispatchArea []
      0 s.mem := h.deeper (k := 24) (by dsimp only; omega) rfl
  have base : S + -24 = S - word 24 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  have value : readLE m1 ptr 1 = kind :=
    (seat.frame.read (tag.mono fun _ h => h.2)).trans kindAt
  rv_window text ex
  simp only [at_, value]
  refine ⟨⟨Nat.mod_one _, tag.mono fun _ h => h.1⟩, ?_⟩
  rcases known with rfl | rfl
  · rw [ite_eq_left (by decide)]
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, at_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, at_⟩

/-- The method calls verifyTapscript on the same record. -/
theorem dispatchPass (code : Linked p I start dispatchText)
    (h : ReadyIn 40 dispatchArea p H sp g depth I start first (dispatch + 98) [(0, 8, link)] cost
      s) :
    CheckedArrives p s fun u =>
      ReadyIn 40 dispatchArea p H sp g depth I start first script [(0, 8, link)] cost u ∧
        u.regs 1 = dispatch + 102 ∧ u.regs 10 = s.regs 10 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩,
    by change _ + _ = _; decide, rfl⟩

/-- The method returns the verdict of verifyTapscript, or true. -/
theorem dispatchLeave (code : Linked p I start dispatchText) {b : Word}
    (place : b = dispatch + 102 ∨ b = dispatch + 88)
    (h : ReadyIn 40 dispatchArea p H sp g depth I start first b [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => (t.pc = link ∧ t.regs 2 = sp + word 24 ∧ t.regs 27 = g) ∧
      t.regs 10 = (if b = dispatch + 88 then 1 else s.regs 10) ∧ t.mem = s.mem := by
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (.head _) (by decide)
  rcases place with rfl | rfl <;>
  · refine from_pc h.pc ?_
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread⟩, trivial⟩

variable {e fee most i : Nat} {sc : Word} {v : Args} {hashKind : UInt8} {outs : List TxOut}
  {tx : Tx} {key sig : List UInt8} {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The tools of verifyTapscript also work with more inputs. -/
theorem ScriptTools.widen {A : StackArea} {J : Word → Prop} {m : Memory}
    (h : ScriptTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    ScriptTools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  ⟨h.verify.widen f, fun t mem => (h.texts t mem).widen f⟩

/-- The tools stay valid while the inputs do. -/
theorem ScriptTools.now {A : StackArea} {m : Memory}
    (h : ScriptTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    ScriptTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The code of the method and the tools of verifyTapscript. -/
structure DispatchTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- verifyTapscript. -/
  script : ScriptTools p lib H depth I start e fee most
  /-- The code. -/
  text : Linked p I start dispatchText

/-- The method returns true for a key of an unknown type. -/
theorem unknownRun (code : Linked p I s.mem dispatchText)
    (tag : Span (fun x => p.readable x ∧ I x) (s.regs 10) 1)
    (kindAt : readLE s.mem (s.regs 10) 1 = 4) (pc : s.pc = dispatch)
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 24 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) :
    Served p lib (fun t => Back s t ∧ t.regs 10 &&& 0xff = 1 ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] 0 s.mem t.mem) s := by
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine RV64.Served.block (dispatchEnter code empty deep pc rfl rfl rfl rfl tag kindAt (.inr rfl))
    fun t ⟨ht, _⟩ => ?_
  rw [ite_eq_right (by decide)] at ht
  refine RV64.Served.block (dispatchLeave code (.inr rfl) ht even)
    fun u ⟨⟨upc, u2, u27⟩, u10, um⟩ => .done ⟨⟨upc, ?_, u27⟩, ?_, ?_⟩
  · rw [u2]
    exact BitVec.sub_add_cancel _ _
  · rw [u10, ite_eq_left rfl]
    decide
  rw [um]
  exact (GoLocals.higher (k := 24) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := [])
    (ht.locals.forget (List.forall_mem_nil _)) frame deep).effect

/-- The method returns the verdict of verifyTapscript for a tapscript
verifier. -/
theorem dispatchRun (tools : DispatchTools p lib H (D - 480) I s.mem e fee most)
    (tag : Span (fun x => p.readable x ∧ I x) (s.regs 10) 1)
    (kindAt : readLE s.mem (s.regs 10) 1 = 3)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) s.mem (s.regs 10) annex ext)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 10 + 120) v key sig annex sc)
    (cache : SigCache.TapCache p lib H e most fee I s.mem sc)
    (given : Given p I s.mem v hashKind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (short : key.length ≤ most ∧ sig.length ≤ most) (pc : s.pc = dispatch)
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 568 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : scriptCost H fee ext annex ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      t.regs 10 &&& 0xff =
        (if verdict outs tx i hashKind annex key sig (some ext) then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] (scriptCost H fee ext annex) s.mem
        t.mem) s := by
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine RV64.Served.block (dispatchEnter tools.text empty (by omega) pc rfl rfl rfl rfl tag kindAt
    (.inl rfl)) fun t ⟨ht, t10⟩ => ?_
  rw [ite_eq_left rfl] at ht
  refine RV64.Served.block (dispatchPass tools.text ht) fun u ⟨hu, u1, u10⟩ => ?_
  have u10 : u.regs 10 = s.regs 10 := u10.trans t10
  have f := hu.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → u.mem x = s.mem x := fun x h => f.same x h.2
  have wide : RecordLeaf (fun x => p.readable x ∧ I x) u.mem (s.regs 10) annex ext := by
    obtain ⟨span, aligned, engine⟩ := leaf
    refine ⟨span, aligned, ?_⟩
    rw [show readLE u.mem (s.regs 10 + 280) 8 = _ from
      read_kept same (span.field 280 8 (by decide))]
    exact engine.kept same
  refine (scriptRun (D := D - 24) (e := e) (fee := fee) (most := most) (ext := ext) (tools := by
      rw [show D - 24 - 456 = D - 480 by omega]
      exact tools.script.now f) (by rw [u10]; exact wide) (by rw [u10]; exact record.kept same)
    (given.kept f.same fun _ => id) (body_.trans (given.tx.body fun x mem => f.same x mem.2).symm)
    long (cache.now (fun _ => id) f.same) short hu.pc
    (by
      rw [hu.stack, hu.thread]
      exact (f.enter (d := D - 24) (top := 16) (Nat.le_refl _) (by change 16 ≤ 40; decide)).rebase)
    hu.locals.cached (by omega) (by rw [u1]; decide)
    (by have := hu.locals.effect.grown.room; omega)).bind fun x ⟨back, bit, effect⟩ => ?_
  rw [hu.stack] at effect
  have hx : ReadyIn 40 dispatchArea p H (s.regs 2 - word 24) (s.regs 27) (D - 24) I s.mem s.mem
      (dispatch + 102) [(0, 8, s.regs 1)] (0 + scriptCost H fee ext annex) x :=
    ⟨back.1.trans u1, back.2.1.trans hu.stack, back.2.2.trans hu.thread,
      hu.locals.step (os := []) (rs := [(8, 8)]) effect (fun _ no => by cases no)
        (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(8, 8)], r.1 + r.2 ≤ 40; decide)⟩
  refine RV64.Served.block (dispatchLeave tools.text (.inl rfl) hx even)
    fun y ⟨⟨ypc, y2, y27⟩, y10, ym⟩ => .done ⟨⟨ypc, ?_, y27⟩, ?_, ?_⟩
  · rw [y2]
    exact BitVec.sub_add_cancel _ _
  · rw [y10, ite_eq_right (by decide)]
    exact bit
  rw [ym]
  rw [Nat.zero_add] at hx
  exact (GoLocals.higher (k := 24) (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := [])
    (hx.locals.forget (List.forall_mem_nil _)) frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
