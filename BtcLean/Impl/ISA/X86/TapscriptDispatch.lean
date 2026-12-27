import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.FrameMove
import BtcLean.Impl.ISA.X86.TaprootBuildRun
import BtcLean.Impl.ISA.X86.Tapscript

/-!
  # The verify method of btcd's signature verifier for tapscript on x86-64

  The method reads the kind of the verifier. Kind 3 is a tapscript verifier, and
  the method passes the same record to verifyTapscript. Kind 4 stands for a key of
  an unknown type, for which every signature is valid.

  Checked claims:
  * A tapscript verifier gets the verdict of verifyTapscript.
  * A key of an unknown type gives true.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- The address of the verify method. -/
abbrev dispatch : Word := btcdAMD64SigVerifierVerifyBase

/-- The code of the verify method. -/
abbrev dispatchText : Word × Array (BitVec 8) := (dispatch, btcdAMD64SigVerifierVerify)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr kind : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The parts of the stack that the method may change. -/
def dispatchArea : List (Nat × Nat) := [(0, 32), (32, 8)]

/-- The method reads the kind of the verifier. -/
theorem dispatchEnter (user : Canonical p) (code : Linked p I start dispatchText)
    (h : GoLocals writerAssert p H ⟨S, D, 8⟩ g I start start [(0, 8)] [] 0 s.mem)
    (deep : 40 ≤ D) (call : Calls dispatch link S g s) (at_ : s.regs 0 = ptr)
    (tag : Span (fun x => p.readable x ∧ I x) ptr 1) (kindAt : readLE start ptr 1 = kind)
    (known : kind = 3 ∨ kind = 4) :
    CheckedArrives p s fun u =>
      ReadyIn 40 dispatchArea p H (S - word 32) g (D - 32) I start start
        (Runs (if kind = 3 then dispatch + 88 else dispatch + 77) (S - word 32) g) [(24, 8, link)]
        0 u ∧ u.regs 0 = ptr := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have bp : S - 8 - 8 = S - word 32 + word 16 := by simp only [word]; bv_decide
  have base : S - word 32 + word 16 - 16 = S - word 32 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 32, D - 32, 40⟩ g I start start dispatchArea
      [(24, 8, link)] 0 s.mem := opened call h 32 (by omega) rfl
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(24, 8, link)]) fun _ => .tail _
  have value : readLE m1 ptr 1 = kind :=
    (seat.frame.read (tag.mono fun _ h => h.2)).trans kindAt
  x86_block text
  simp only [zeroAdd, addZero, base, at_, value]
  refine ⟨user.read (tag.mono fun _ h => h.1), ?_⟩
  rcases known with rfl | rfl
  · rw [ite_eq_left (by decide)]
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩, at_⟩
  rw [ite_eq_left (by decide)]
  x86_block text
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩, at_⟩

/-- The method calls verifyTapscript on the same record. -/
theorem dispatchPass (user : Canonical p) (code : Linked p I start dispatchText)
    (h : ReadyIn 40 dispatchArea p H sp g depth I start first (Runs (dispatch + 88) sp g)
      [(24, 8, link)] cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      ReadyIn 40 dispatchArea p H sp g depth I start first (Calls script (dispatch + 93) sp g)
        [(24, 8, link)] cost u ∧ u.regs 0 = s.regs 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [run.stack]
  exact ⟨below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl⟩

/-- The method returns the verdict of verifyTapscript, or true. -/
theorem dispatchLeave (user : Canonical p) (code : Linked p I start dispatchText) {b : Word}
    (place : b = dispatch + 93 ∨ b = dispatch + 77)
    (h : ReadyIn 40 dispatchArea p H sp g depth I start first (Runs b sp g) [(24, 8, link)] cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 32) g t ∧
      t.regs 0 = (if b = dispatch + 77 then 1 else s.regs 0) ∧ t.mem = s.mem := by
  have run := h.run
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 24) 8 = link := h.locals.holds (24, 8, link) (.head _)
  rcases place with rfl | rfl
  · refine from_pc run.pc ?_
    rw [ite_eq_right (by decide)]
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 16) (by decide), h.get user (q := 24) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩
  refine from_pc run.pc ?_
  rw [ite_eq_left rfl]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 16) (by decide), h.get user (q := 24) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

variable {e fee most i : Nat} {v : Args} {hashKind : UInt8} {outs : List TxOut}
  {tx : Tx} {key sig : List UInt8} {annex : Option (List UInt8)} {ext : ScriptPathExtension}
  {sc : Word}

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
theorem unknownRun (user : Canonical p) (code : Linked p I s.mem dispatchText)
    (tag : Span (fun x => p.readable x ∧ I x) (s.regs 0) 1)
    (kindAt : readLE s.mem (s.regs 0) 1 = 4) (call : Calls dispatch link S g s)
    (frame : GoFrame p H ⟨S, D, 8⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 40 ≤ D) :
    Served p lib (fun t => Runs link S g t ∧ t.regs 0 &&& 0xff = 1 ∧
      GoEffect p writerAssert H S [(S, 8)] 0 s.mem t.mem) s := by
  have empty : GoLocals writerAssert p H ⟨S, D, 8⟩ g I s.mem s.mem [(0, 8)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (dispatchEnter user code empty deep call rfl tag kindAt (.inr rfl))
    fun t ⟨ht, _⟩ => ?_
  rw [ite_eq_right (by decide)] at ht
  refine .block (dispatchLeave user code (.inr rfl) ht call.canonical) fun u ⟨ur, u0, um⟩ =>
    .done ⟨?_, ?_, ?_⟩
  · rwa [show S - word 32 + word 32 = S from BitVec.sub_add_cancel _ _] at ur
  · rw [u0, ite_eq_left rfl]
    decide
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 8⟩ [(0, 8)]) 0 s.mem t.mem :=
    (closed (k := 32) (T := 8) (area := [(0, 8)]) ht.locals frame (by omega)).effect
  rw [um]
  rwa [show GoLocals.parts ⟨S, D, 8⟩ [(0, 8)] = [(S, 8)] from
    congrArg (fun a => [(a, 8)]) (BitVec.add_zero S)] at done

/-- The method returns the verdict of verifyTapscript for a tapscript
verifier. -/
theorem dispatchRun (tools : DispatchTools p lib H (D - 496) I s.mem e fee most)
    (tag : Span (fun x => p.readable x ∧ I x) (s.regs 0) 1)
    (kindAt : readLE s.mem (s.regs 0) 1 = 3)
    (leaf : RecordLeaf (fun x => p.readable x ∧ I x) s.mem (s.regs 0) annex ext)
    (record : VerifierWith (fun x => p.readable x ∧ I x) s.mem (s.regs 0 + 120) v key sig annex sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I s.mem sc)
    (given : Given p I s.mem v hashKind i outs most) (body_ : tx.body = TxRead.body s.mem v.tx)
    (long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most)
    (short : key.length ≤ most ∧ sig.length ≤ most) (call : Calls dispatch link S g s)
    (frame : GoFrame p H ⟨S, D, 8⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 16 ≤ e ∧ e + 600 ≤ D) (room : scriptCost H fee ext annex ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      t.regs 0 &&& 0xff =
        (if verdict outs tx i hashKind annex key sig (some ext) then 1 else 0) ∧
      GoEffect p writerAssert H S [(S, 8)] (scriptCost H fee ext annex) s.mem t.mem) s := by
  have user := tools.script.verify.hash.user
  have empty : GoLocals writerAssert p H ⟨S, D, 8⟩ g I s.mem s.mem [(0, 8)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (dispatchEnter user tools.text empty (by omega) call rfl tag kindAt (.inl rfl))
    fun t ⟨ht, t0⟩ => ?_
  rw [ite_eq_left rfl] at ht
  refine .block (dispatchPass user tools.text ht (by omega)) fun u ⟨hu, u0⟩ => ?_
  have u0 : u.regs 0 = s.regs 0 := u0.trans t0
  have f := hu.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → u.mem x = s.mem x := fun x h => f.same x h.2
  have wide : RecordLeaf (fun x => p.readable x ∧ I x) u.mem (s.regs 0) annex ext := by
    obtain ⟨span, aligned, engine⟩ := leaf
    refine ⟨span, aligned, ?_⟩
    rw [show readLE u.mem (s.regs 0 + 280) 8 = _ from
      read_kept same (span.field 280 8 (by decide))]
    exact engine.kept same
  have top : S - word 32 + 32 = S := BitVec.sub_add_cancel _ _
  refine (scriptRun (D := D - 32) (e := e) (fee := fee) (most := most) (ext := ext) (tools := by
      rw [show D - 32 - 464 = D - 496 by omega]
      exact tools.script.now f) (by rw [u0]; exact wide) (by rw [u0]; exact record.kept same)
    (cache.now (fun _ => id) f.same)
    (given.kept f.same fun _ => id) (body_.trans (given.tx.body fun x mem => f.same x mem.2).symm)
    long short hu.run
    (f.enter (d := D - 32) (top := 8) (Nat.le_refl _) (by change 8 ≤ 40; decide)).rebase
    hu.locals.cached (by omega) (by have := hu.locals.effect.grown.room; omega)).bind
    fun x ⟨back, bit, effect⟩ => ?_
  have hx : ReadyIn 40 dispatchArea p H (S - word 32) g (D - 32) I s.mem s.mem
      (Runs (dispatch + 93) (S - word 32) g) [(24, 8, link)] (0 + scriptCost H fee ext annex) x :=
    ⟨back, hu.locals.step (os := []) (rs := [(0, 8)]) (by
        change GoEffect p writerAssert H (S - word 32) [(S - word 32 + 0, 8)] _ _ _
        rw [show S - word 32 + 0 = S - word 32 from BitVec.add_zero _]
        exact effect) (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
      (by change ∀ r ∈ [(0, 8)], r.1 + r.2 ≤ 40; decide)⟩
  refine Served.block (dispatchLeave user tools.text (.inl rfl) hx call.canonical)
    fun y ⟨yr, y0, ym⟩ => .done ⟨top ▸ yr, ?_, ?_⟩
  · rw [y0, ite_eq_right (by decide)]
    exact bit
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 8⟩ [(0, 8)]) _ s.mem x.mem :=
    (closed (k := 32) (T := 8) (area := [(0, 8)]) hx.locals frame (by omega)).effect
  rw [ym]
  rw [Nat.zero_add] at done
  rwa [show GoLocals.parts ⟨S, D, 8⟩ [(0, 8)] = [(S, 8)] from
    congrArg (fun a => [(a, 8)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
