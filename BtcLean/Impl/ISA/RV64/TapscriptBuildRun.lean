import BtcLean.Impl.ISA.RV64.TapscriptBuild
import BtcLean.Impl.ISA.RV64.TaprootBuildRun
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The whole constructor of a tapscript verifier in btcd on RV64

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

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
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
  MakerLeaves (S - word 136) g link t ∧
    Made p H ⟨S, D, 352⟩ I start (S + 8) vm key sig annex ext (t.regs 10) t.mem ∧
    GoLocals writerAssert p H ⟨S - word 136, D - 136, 488⟩ g I start first makerArea [] cost t.mem

/-- The constructor turns the new record into its result. -/
private theorem finishRecord (code : Linked p I start makerText)
    (h : InMaker p H (S - word 136) g (D - 136) I start start (maker + 186) (late link vm) cost s)
    (error : s.regs 11 = 0) (own : GoOwned p H ⟨S - word 136, D - 136, 488⟩ I (s.regs 10) 160 s.mem)
    (free : ∀ j, j < 160 → ¬H.live start (s.regs 10 + word j)) {kind : UInt8} {body : List UInt8}
    (record : VerifierAt (fun x => p.readable x ∧ Among I [(s.regs 10, 160)] x) s.mem (s.regs 10)
      (engineArgs start vm kind) key body annex)
    (engine : EngineLeaf (fun x => p.readable x ∧ I x) start vm annex ext)
    (size : key.length = 32) (result : parsed key sig = some (kind, body))
    (frame : GoFrame p H ⟨S, D, 352⟩ g I start start) (deep : 136 ≤ D)
    (even : link &&& ~~~1 = link) :
    Served p lib (Delivers p H S g link vm D I start start cost key sig annex ext) s := by
  obtain ⟨o, at_⟩ : ∃ o, o = s.regs 10 := ⟨_, rfl⟩
  rw [← at_] at own free record
  have base := h.locals.frame
  refine RV64.Served.block (makerGood code h.restart error) fun t ⟨ht, ⟨t5, t6⟩, t10⟩ => ?_
  refine (rounds (fun t off n turn hx a b => clearRecord code hx turn a b) ht t5 t6).bind
    fun u ⟨hu, u5, ku⟩ => ?_
  have u10 : u.regs 10 = o := (ku 10 (by decide)).trans (t10.trans at_.symm)
  refine RV64.Served.block (copyLow code hu u5 u10 record.aligned own base)
    fun v ⟨hv, v6, v10⟩ => ?_
  refine RV64.Served.block (copyHigh code hv v6 v10 record.aligned own base even)
    fun w ⟨wr, w10, w11, locals⟩ => .done ?_
  have done : GoLocals writerAssert p H ⟨S - word 136, D - 136, 488⟩ g I start start makerArea []
      cost w.mem :=
    ⟨locals.frame, h.locals.effect.trans locals.effect, List.forall_mem_nil _,
      List.forall_mem_nil _, locals.cached⟩
  refine ⟨wr, ?_, done⟩
  have source : GoFrame p H ⟨S - word 136, D - 136, 488⟩ g (Among I [(o, 160)]) s.mem s.mem :=
    base.rebase.sources fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .owned own
  have same : ∀ x, (p.readable x ∧ Among I [(o, 160)] x) → w.mem x = s.mem x := by
    refine fun x h => (source.after locals.effect fun x mem r one => ?_).same x h.2
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact source.spare ((by decide : ∀ q ∈ makerArea, q.1 + q.2 ≤ 488) q inner) x mem
  have mine := (own.after locals.effect.grown).higher (k := 136) (a := ⟨S, D, 352⟩) frame deep
  have area : Span p.readable (S + 8) 288 :=
    frame.held.high frame.held.read (off := 8) (n := 288) (by change _ ≤ 352; decide)
  have shift (n : Nat) : S - word 136 + word (144 + n) = S + 8 + word n := by
    rw [word, word, word, BitVec.ofNat_add]
    bv_decide
  have known (off n : Nat) (x : Word) (mem : (144 + off, n, x) ∈
      (144, 1, 3) :: (424, 8, vm) :: recorded s.mem o 20) :
      readLE w.mem (S + 8 + word off) n = x := by
    rw [← shift]
    exact locals.holds _ mem
  unfold Made
  rw [ite_eq_left size, result]
  refine ⟨w10, o, mine, free, .of_words record ?_ same ?_
    (Among.span (r := (S + 8, 288)) area (.head _)) ?_ ?_ (known 280 8 vm (.tail _ (.head _)))
    fun i small => ?_⟩
  · exact (engine.kept fun x h => locals.frame.same x h.2).wider fun x h => ⟨h.1, .inl h.2⟩
  · exact fun x h => ⟨h.1, h.2.imp_right fun ⟨r, mem, near⟩ => ⟨r, .tail _ mem, near⟩⟩
  · have align := frame.aligned
    dsimp only at align
    rw [BitVec.toNat_add]
    change (S.toNat + 8) % 2 ^ 64 % 8 = 0
    omega
  · have := known 0 1 3 (.head _)
    rwa [show S + 8 + word 0 = S + 8 from BitVec.add_zero _] at this
  rw [BitVec.add_assoc (S + 8), show (120 : Word) + word (8 * i) = word (120 + 8 * i) from
    (BitVec.ofNat_add 120 _).symm]
  refine known _ 8 _ (.tail _ (.tail _ (List.mem_map.mpr ⟨i, List.mem_range.mpr small, ?_⟩)))
  rw [show 144 + (120 + 8 * i) = 264 + 8 * i by omega]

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
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 10) (s.regs 11) (s.regs 12) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 13) (s.regs 14) (s.regs 15) sig)
    (engine : EngineAt (fun x => p.readable x ∧ I x) s.mem (s.regs 16) annex ext)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 10 ≠ 0)
    (pc : s.pc = maker) (frame : GoFrame p H ⟨s.regs 2, D, 352⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 288 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : buildCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Made p H ⟨s.regs 2, D, 352⟩ I s.mem (s.regs 2 + 8) (s.regs 16) key sig annex ext (t.regs 10)
        t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 344)] (buildCost H fee) s.mem t.mem)
      s := by
  have code := tools.text
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 352⟩ (s.regs 27) I s.mem s.mem [(8, 344)] []
      0 s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine Served.mono (post := Delivers p H (s.regs 2) (s.regs 27) (s.regs 1) (s.regs 16) D I s.mem
    s.mem (buildCost H fee) key sig annex ext) ?_
    fun t ⟨⟨tpc, t2, t27⟩, made, locals⟩ => ⟨⟨tpc, ?_, t27⟩, made, ?_⟩
  · refine RV64.Served.block (makerEnter code empty (by omega) pc rfl rfl rfl)
      fun t ⟨ht, keep, t5, t6⟩ => ?_
    refine (rounds (fun t off n turn hx a b => clearEntry code hx turn a b) ht t5 t6).bind
      fun u ⟨hu, u5, ku⟩ => ?_
    have k (n : Nat) (mem : n ∈ [10, 11, 12, 13, 14, 15, 16] := by decide) :
        u.regs n = s.regs n := (ku n mem).trans (keep n mem)
    have length : key.length < 2 ^ 64 := lt_of_le_of_lt keys.room (s.regs 12).isLt
    refine RV64.Served.block (makerTest (n := key.length) code hu u5 ((k 11).trans keys.size)
      length) fun v ⟨hv, kv⟩ => ?_
    have k (n : Nat) (mem : n ∈ [10, 11, 12, 13, 14, 15, 16] := by decide) :
        v.regs n = s.regs n := (kv n mem).trans (k n mem)
    have top : s.regs 2 - word 136 + word 144 = s.regs 2 + 8 := by
      simp only [word]
      bv_decide
    by_cases size : key.length = 32
    · rw [ite_eq_left size] at hv
      refine RV64.Served.block (makerCall code hv engine (k 16)) fun t ⟨ht, t1, passes⟩ => ?_
      have k (n : Nat) (mem : n ∈ [10, 11, 12, 13, 14, 15] := by decide) : t.regs n = s.regs n :=
        (passes.slices n mem).trans (k n ((by decide : ∀ n ∈ [10, 11, 12, 13, 14, 15],
          n ∈ [10, 11, 12, 13, 14, 15, 16]) n mem))
      have f := ht.locals.frame
      have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
      refine (buildRun (D := D - 136) (key := key) (sig := sig) (annex := annex)
        (tools.build.now f)
        (by rw [k 10, k 11, k 12]; exact keys.kept same fun _ => id)
        (by rw [k 13, k 14, k 15]; exact sigs.kept same fun _ => id)
        (by rw [passes.annex.1, passes.annex.2.1, passes.annex.2.2]
            exact engine.2.2.2.2.reg.kept same) short (by rw [k 10]; exact full) passes.cache ht.pc
        (by rw [ht.stack, ht.thread]
            exact (f.enter (d := D - 136) (top := 136) (Nat.le_refl _)
              (by change 136 ≤ 488; decide)).rebase)
        ht.locals.cached (by omega) (by rw [t1]; decide)
        (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, built, effect⟩ => ?_
      rw [ht.stack] at effect
      have hu : InMaker p H (s.regs 2 - word 136) (s.regs 27) (D - 136) I s.mem s.mem (maker + 186)
          (late (s.regs 1) (s.regs 16)) (0 + buildCost H fee) u :=
        ⟨back.1.trans t1, back.2.1.trans ht.stack, back.2.2.trans ht.thread,
          ht.locals.step (os := []) (rs := [(8, 128)]) effect (fun _ no => by cases no)
          (of_decide_eq_true rfl) (by decide)
          (by change ∀ r ∈ [(8, 128)], r.1 + r.2 ≤ 488; decide)⟩
      rw [Nat.zero_add] at hu
      unfold Built at built
      cases result : parsed key sig with
      | none =>
        rw [result] at built
        refine RV64.Served.block (makerFail code (hu.forget fun _ => .tail _) built)
          fun v ⟨hv, ⟨v5, v6⟩, v11⟩ => ?_
        refine (rounds (fun t off n turn hx a b => clearError code hx turn a b) hv v5 v6).bind
          fun w ⟨hw, w5, kw⟩ => ?_
        refine RV64.Served.block (makerRefuse code hw w5 even)
          fun y ⟨yr, y10, locals⟩ => .done ⟨yr, ?_, locals⟩
        unfold Made
        rw [ite_eq_left size, result]
        exact y10.trans_ne ((kw 11 (by decide)).trans_ne (v11.trans_ne built))
      | some x =>
        obtain ⟨kind, body⟩ := x
        rw [result] at built
        obtain ⟨u11, own, free, record⟩ := built
        have base := hu.locals.frame
        have args : argsOf kind t.regs = engineArgs s.mem (s.regs 16) kind := by
          rw [argsOf, engineArgs, passes.hashes, passes.tx, passes.index, passes.prevs,
            passes.count]
        rw [args] at record
        rw [ht.stack] at own
        exact finishRecord code hu u11 (own.taller f free fun _ => id)
          (fun j hj was => free j hj (ht.locals.effect.grown.live _ was)) record engine.2.2 size
          result frame (by omega) even
    rw [ite_eq_right size] at hv
    refine RV64.Served.block (makerUnknown code hv even)
      fun w ⟨wr, w10, locals⟩ => .done ⟨wr, ?_, ?_⟩
    · unfold Made
      rw [ite_eq_right size]
      refine ⟨w10, ?_⟩
      have := locals.holds (144, 1, 4) (.head _)
      rwa [show s.regs 2 - word 136 + word 144 = s.regs 2 + 8 from top] at this
    exact (locals.forget (List.forall_mem_nil _)).weaken (Nat.zero_le _)
  · rw [t2]
    exact BitVec.sub_add_cancel _ _
  exact (GoLocals.higher (k := 136) (a := ⟨s.regs 2, D, 352⟩) (area := [(8, 344)]) (l := []) locals
    frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
