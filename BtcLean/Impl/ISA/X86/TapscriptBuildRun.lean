import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.TapscriptBuild
import BtcLean.Impl.ISA.X86.TaprootBuildRun

/-!
  # The whole constructor of a tapscript verifier in btcd on x86-64

  This module joins newBaseTapscriptSigVerifier with the constructor of the
  Taproot verifier. The result area of the caller then holds a record that the
  verifyTapscript method accepts as its receiver.

  Checked claims:
  * A key of 32 bytes gives a record exactly if the parse step of the reference
    succeeds, and otherwise an error.
  * A key of any other length gives the kind of an unknown key without an error.
  * The record describes the key, the signature without its hash type, the hash
    type and the arguments from the engine.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link vm o : Word}
  {D depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {key sig : List UInt8} {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The conclusion for the frame of the constructor. -/
private def Delivers (p : Permissions) (H : GoHeap) (S g link vm : Word) (D : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (key sig : List UInt8) (annex : Option (List UInt8))
    (ext : ScriptPathExtension) (t : State) : Prop :=
  Runs link S g t ∧ Made p H ⟨S, D, 344⟩ I start S vm key sig annex ext (t.regs 0) t.mem ∧
    GoLocals writerAssert p H ⟨S - word 152, D - 152, 496⟩ g I start first makerArea [] cost t.mem

/-- The constructor turns the new record into its result. -/
private theorem finishRecord (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H (S - word 152) g (D - 152) I start start (Runs (maker + 247) (S - word 152) g)
      (late link vm) cost s) (error : s.regs 3 = 0)
    (own : GoOwned p H ⟨S - word 152, D - 152, 496⟩ I (s.regs 0) 160 s.mem)
    (free : ∀ j, j < 160 → ¬H.live start (s.regs 0 + word j)) {kind : UInt8} {body : List UInt8}
    (record : VerifierAt (fun x => p.readable x ∧ Among I [(s.regs 0, 160)] x) s.mem (s.regs 0)
      (engineArgs start vm kind) key body annex)
    (engine : EngineLeaf (fun x => p.readable x ∧ I x) start vm annex ext)
    (size : key.length = 32) (result : parsed key sig = some (kind, body))
    (frame : GoFrame p H ⟨S, D, 344⟩ g I start start) (deep : 152 ≤ D)
    (canonical : link.toNat < 2 ^ 47) :
    Served p lib (Delivers p H S g link vm D I start start cost key sig annex ext) s := by
  obtain ⟨o, at_⟩ : ∃ o, o = s.regs 0 := ⟨_, rfl⟩
  rw [← at_] at own free record
  have base := h.locals.frame
  refine Served.block (makerGood code h.restart error) fun t ⟨ht, ⟨t1, t2⟩, t0⟩ => ?_
  refine (rounds (fun t off n turn hx a b => clearRecord user code hx turn a b) ht t1 t2).bind
    fun u ⟨hu, u1, ku⟩ => ?_
  have u0 : u.regs 0 = o := (ku 0 (by decide) (by decide) (by decide)).trans (t0.trans at_.symm)
  refine Served.block (copyLow user code hu u1 u0 own base) fun v ⟨hv, v1, v0⟩ => ?_
  refine Served.block (copyHigh user code hv v1 v0 own base canonical)
    fun w ⟨wr, w0, w3, locals⟩ => .done ?_
  have top : S - word 152 + 152 = S := BitVec.sub_add_cancel _ _
  have done : GoLocals writerAssert p H ⟨S - word 152, D - 152, 496⟩ g I start start makerArea []
      cost w.mem :=
    ⟨locals.frame, h.locals.effect.trans locals.effect, List.forall_mem_nil _,
      List.forall_mem_nil _, locals.cached⟩
  refine ⟨top ▸ wr, ?_, done⟩
  have source : GoFrame p H ⟨S - word 152, D - 152, 496⟩ g (Among I [(o, 160)]) s.mem s.mem :=
    base.rebase.sources fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .owned own
  have same : ∀ x, (p.readable x ∧ Among I [(o, 160)] x) → w.mem x = s.mem x := by
    refine fun x h => (source.after locals.effect fun x mem r one => ?_).same x h.2
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact source.spare ((by decide : ∀ q ∈ makerArea, q.1 + q.2 ≤ 496) q inner) x mem
  have mine := (own.after locals.effect.grown).higher (k := 152) (a := ⟨S, D, 344⟩) frame deep
  have area : Span p.readable S 288 := by
    have := frame.held.high frame.held.read (off := 0) (n := 288) (by change _ ≤ 344; decide)
    rwa [show S + word 0 = S from BitVec.add_zero _] at this
  have shift (n : Nat) : S - word 152 + word (152 + n) = S + word n := by
    rw [word, word, word, BitVec.ofNat_add]
    bv_decide
  have known (off n : Nat) (x : Word) (mem : (152 + off, n, x) ∈
      (152, 1, 3) :: (432, 8, vm) :: recorded s.mem o 20) : readLE w.mem (S + word off) n = x := by
    rw [← shift]
    exact locals.holds _ mem
  unfold Made
  rw [ite_eq_left size, result]
  refine ⟨w0, o, mine, free, .of_words record ?_ same ?_ (Among.span (r := (S, 288)) area (.head _))
    frame.aligned ?_ (known 280 8 vm (.tail _ (.head _))) fun i small => ?_⟩
  · exact (engine.kept fun x h => locals.frame.same x h.2).wider fun x h => ⟨h.1, .inl h.2⟩
  · exact fun x h => ⟨h.1, h.2.imp_right fun ⟨r, mem, near⟩ => ⟨r, .tail _ mem, near⟩⟩
  · have := known 0 1 3 (.head _)
    rwa [show S + word 0 = S from BitVec.add_zero _] at this
  rw [BitVec.add_assoc, show (120 : Word) + word (8 * i) = word (120 + 8 * i) from
    (BitVec.ofNat_add 120 _).symm]
  refine known _ 8 _ (.tail _ (.tail _ (List.mem_map.mpr ⟨i, List.mem_range.mpr small, ?_⟩)))
  rw [show 152 + (120 + 8 * i) = 272 + 8 * i by omega]

/-- The code of the constructor and the constructor that it calls. -/
structure MakerTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The constructor of the Taproot verifier. -/
  build : BuildTools p lib H depth I start e fee most
  /-- The code. -/
  text : Linked p I start makerText

/-- newBaseTapscriptSigVerifier writes the record of a verifier, an error or the
kind of an unknown key. -/
theorem makerRun (tools : MakerTools p lib H depth I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 0) (s.regs 3) (s.regs 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 7) (s.regs 6) (s.regs 8) sig)
    (engine : EngineAt (fun x => p.readable x ∧ I x) s.mem (s.regs 9) annex ext)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 0 ≠ 0)
    (call : Calls maker link S g s) (frame : GoFrame p H ⟨S, D, 344⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 328 ≤ D)
    (room : buildCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      Made p H ⟨S, D, 344⟩ I s.mem S (s.regs 9) key sig annex ext (t.regs 0) t.mem ∧
      GoEffect p writerAssert H S [(S, 344)] (buildCost H fee) s.mem t.mem) s := by
  have user := tools.build.parse.user
  have code := tools.text
  have canonical := call.canonical
  have empty : GoLocals writerAssert p H ⟨S, D, 344⟩ g I s.mem s.mem [(0, 344)] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine Served.mono (post := Delivers p H S g link (s.regs 9) D I s.mem s.mem (buildCost H fee)
    key sig annex ext) ?_ fun t ⟨tr, made, locals⟩ => ⟨tr, made, ?_⟩
  · refine Served.block (makerEnter user code empty (by omega) call) fun t ⟨ht, keep, t2, t12⟩ => ?_
    refine (rounds (fun t off n turn hx a b => clearEntry user code hx turn a b) ht t2 t12).bind
      fun u ⟨hu, u2, ku⟩ => ?_
    have k (n : Nat) (mem : n ∈ [0, 1, 3, 6, 7, 8, 9] := by decide) : u.regs n = s.regs n :=
      (ku n mem (by rintro rfl; simp at mem) (by rintro rfl; simp at mem)).trans (keep n mem)
    have length : key.length < 2 ^ 64 := lt_of_le_of_lt keys.room (s.regs 1).isLt
    refine Served.block (makerTest (n := key.length) user code hu u2 ((k 3).trans keys.size)
      length) fun v ⟨hv, kv⟩ => ?_
    have k (n : Nat) (mem : n ∈ [0, 1, 3, 6, 7, 8, 9] := by decide) : v.regs n = s.regs n :=
      (kv n mem).trans (k n mem)
    have top : S - word 152 + 152 = S := BitVec.sub_add_cancel _ _
    by_cases size : key.length = 32
    · rw [ite_eq_left size] at hv
      refine Served.block (makerCall user code hv (by omega) engine (k 9))
        fun t ⟨ht, kt, t9, t10, t11⟩ => ?_
      have k (n : Nat) (mem : n ∈ [0, 1, 3, 6, 7, 8] := by decide) : t.regs n = s.regs n :=
        (kt n mem).trans (k n ((by decide : ∀ n ∈ [0, 1, 3, 6, 7, 8],
          n ∈ [0, 1, 3, 6, 7, 8, 9]) n mem))
      have f := ht.locals.frame
      have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
      refine (buildRun (D := D - 152) (key := key) (sig := sig) (annex := annex)
        (w := engineWords s.mem (s.regs 9)) (tools.build.now f)
        (by rw [k 0, k 3, k 1]; exact keys.kept same fun _ => id)
        (by rw [k 7, k 6, k 8]; exact sigs.kept same fun _ => id)
        (fun f mem => ht.locals.holds f (List.mem_append_left _ mem))
        (engine.2.2.2.2.reg.kept same) short (by rw [k 0]; exact full) t11 ht.run
        (f.enter (d := D - 152) (top := 128) (Nat.le_refl _) (by change 128 ≤ 496; decide)).rebase
        ht.locals.cached (by omega)
        (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, built, effect⟩ => ?_
      have hu : InMaker p H (S - word 152) g (D - 152) I s.mem s.mem
          (Runs (maker + 247) (S - word 152) g) (late link (s.regs 9)) (0 + buildCost H fee) u :=
        ⟨back, (ht.locals.forget fun _ mem => List.mem_append_right _ mem).step (os := [])
          (rs := [(56, 72)]) effect (fun _ no => by cases no)
          (of_decide_eq_true rfl) (by decide)
          (by change ∀ r ∈ [(56, 72)], r.1 + r.2 ≤ 496; decide)⟩
      rw [Nat.zero_add] at hu
      unfold Built at built
      cases result : parsed key sig with
      | none =>
        rw [result] at built
        refine Served.block (makerFail code (hu.forget fun _ => .tail _) built)
          fun v ⟨hv, ⟨v2, v6⟩, v3⟩ => ?_
        refine (rounds (fun t off n turn hx a b => clearError user code hx turn a b) hv v2 v6).bind
          fun w ⟨hw, w2, kw⟩ => ?_
        refine Served.block (makerRefuse user code hw w2 canonical)
          fun y ⟨yr, y0, locals⟩ => .done ⟨top ▸ yr, ?_, locals⟩
        unfold Made
        rw [ite_eq_left size, result]
        exact y0.trans_ne ((kw 3 (by decide) (by decide) (by decide)).trans_ne
          (v3.trans_ne built))
      | some x =>
        obtain ⟨kind, body⟩ := x
        rw [result] at built
        obtain ⟨u3, own, free, record⟩ := built
        have base := hu.locals.frame
        have args : argsOf kind t.regs (engineWords s.mem (s.regs 9)) =
            engineArgs s.mem (s.regs 9) kind := by
          rw [argsOf, engineArgs, t9, t10]
          rfl
        rw [args] at record
        exact finishRecord user code hu u3 ((New.of_owned own free).owned f)
          (fun j hj was => free j hj (ht.locals.effect.grown.live _ was)) record engine.2.2 size
          result frame (by omega) canonical
    rw [ite_eq_right size] at hv
    refine Served.block (makerUnknown user code hv canonical)
      fun w ⟨wr, w0, locals⟩ => .done ⟨top ▸ wr, ?_, ?_⟩
    · unfold Made
      rw [ite_eq_right size]
      refine ⟨w0, ?_⟩
      have := locals.holds (152, 1, 4) (.head _)
      rwa [show S - word 152 + word 152 = S from top] at this
    exact (locals.forget (List.forall_mem_nil _)).weaken (Nat.zero_le _)
  have done : GoEffect p writerAssert H S (GoLocals.parts ⟨S, D, 344⟩ [(0, 344)]) _ s.mem t.mem :=
    (closed (k := 152) (T := 344) (area := [(0, 344)]) locals frame (by omega)).effect
  rwa [show GoLocals.parts ⟨S, D, 344⟩ [(0, 344)] = [(S, 344)] from
    congrArg (fun a => [(a, 344)]) (BitVec.add_zero S)] at done

end BtcLean.Impl.ISA.X86.Taproot
