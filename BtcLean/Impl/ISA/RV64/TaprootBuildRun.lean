import BtcLean.Impl.ISA.RV64.TaprootBuild
import BtcLean.Impl.ISA.RV64.TaprootParseRun
import BtcLean.Impl.ISA.RV64.TaprootVerify
import BtcLean.Impl.ISA.TaprootWitness

/-!
  # The whole constructor of a Taproot verifier in btcd on RV64

  This module joins newTaprootSigVerifier with the parse step and the
  allocator. The new record refers to the slices of the caller, and the caller
  can pass it to the Verify method as an input.

  Checked claims:
  * The constructor returns a record exactly if the parse step of the
    reference succeeds, and otherwise it returns an error.
  * The record describes the key, the signature without its hash type, the
    hash type and the arguments of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code and the services of the constructor and of the record. -/
structure BuildTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (I : Word → Prop) (start : Memory) (e fee most : Nat) : Prop where
  /-- The Verify method. -/
  verify : VerifierTools p lib H depth I start e fee most
  /-- The parse step. -/
  parse : ParseTools p lib H I start e fee most
  /-- The constructor. -/
  text : Linked p I start (build, btcdRV64NewTaprootSigVerifier)

/-- The arguments of the signature hash among the arguments of the
constructor. -/
def argsOf (kind : UInt8) (r : Nat → Word) : Args :=
  ⟨r 20, kind.toUInt32, r 16, r 17, r 8, r 9⟩

/-- The heap that the constructor takes at most. -/
def buildCost (H : GoHeap) (fee : Nat) : Nat := parseCost H fee + H.charge 160

/-- The result of the constructor. A record lies in a new object, with the
signature cache of the call. -/
def Built (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (r : Nat → Word) (key sig : List UInt8) (annex : Option (List UInt8)) (t : State) : Prop :=
  match parsed key sig with
  | some (kind, body) => t.regs 11 = 0 ∧ GoOwned p H a I (t.regs 10) 160 t.mem ∧
      (∀ j, j < 160 → ¬H.live start (t.regs 10 + word j)) ∧
      VerifierWith (fun x => p.readable x ∧ Among I [(t.regs 10, 160)] x) t.mem (t.regs 10)
        (argsOf kind r) key body annex (r 19)
  | none => t.regs 11 ≠ 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr len cap o : Word}
  {D depth cost e fee most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {key sig body whole : List UInt8} {annex : Option (List UInt8)} {kind : UInt8} {r : Nat → Word}

/-- The filled object describes the verifier. -/
theorem built_record {m first : Memory} (fill : Filled o 160 first (built kind ptr 64 cap r) m)
    (frame : ∀ x, I x → m x = start x) (own : Span p.readable o 160) (align : o.toNat % 8 = 0)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start (r 10) (r 11) (r 12) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start ptr 64 cap body)
    (wholes : SliceReg (fun x => p.readable x ∧ I x) start (r 13) (r 14) (r 15) whole)
    (more : AnnexReg (fun x => p.readable x ∧ I x) start (r 21) (r 22) (r 23) annex)
    (full : r 10 ≠ 0) (size : key.length = 32) (part : whole.take 64 = body) :
    VerifierWith (fun x => p.readable x ∧ Among I [(o, 160)] x) m o (argsOf kind r) key body
      annex (r 19) := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x h => frame x h.2
  have sub : ∀ x, (p.readable x ∧ I x) → p.readable x ∧ Among I [(o, 160)] x :=
    fun x h => ⟨h.1, .inl h.2⟩
  have first : readLE m o 8 = r 10 := by
    have := fill.holds (0, 8, r 10) (by field_mem)
    rwa [show o + word 0 = o from BitVec.add_zero _] at this
  have get (off : Nat) (w : Word) (mem : (off, 8, w) ∈ built kind ptr 64 cap r) :
      readLE m (o + word off) 8 = w := fill.holds (off, 8, w) mem
  have shift (a b : Nat) (w : Word) (mem : (a + b, 8, w) ∈ built kind ptr 64 cap r) :
      readLE m (o + word a + word b) 8 = w := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact get (a + b) w mem
  exact {
    aligned := align
    span := Among.span (r := (o, 160)) own (.head _)
    full := fun _ => by rw [first]; exact full
    key := (keys.kept same sub).at_ first (get 8 _ (by field_mem)) (get 16 _ (by field_mem))
    sig := (sigs.kept same sub).at_ (get 48 _ (by field_mem)) (shift 48 8 _ (by field_mem))
      (shift 48 16 _ (by field_mem))
    type := (fill.holds (72, 4, _) (by field_mem)).trans (by
      simp only [typeWord, argsOf, UInt8.toBitVec_toUInt32]
      bv_decide)
    cache := get 80 _ (by field_mem)
    whole := fun _ => ⟨size, whole, (wholes.kept same sub).at_ (get 24 _ (by field_mem))
      (shift 24 8 _ (by field_mem)) (shift 24 16 _ (by field_mem)), part⟩
    hashes := get 88 _ (by field_mem)
    tx := get 96 _ (by field_mem)
    index := get 104 _ (by field_mem)
    plain := fun none => by
      subst none
      exact (get 112 _ (by field_mem)).trans more
    annex := fun a some => by
      subst some
      have ptr : readLE m (o + 112) 8 = r 21 := get 112 _ (by field_mem)
      exact ⟨by rw [ptr]; exact more.1, (more.2.kept same sub).at_ ptr
        (shift 112 8 _ (by field_mem)) (shift 112 16 _ (by field_mem))⟩
    prevs := get 136 _ (by field_mem)
    count := get 144 _ (by field_mem) }

/-- newTaprootSigVerifier returns the record of a verifier or an error. -/
theorem buildRun (tools : BuildTools p lib H depth I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 10) (s.regs 11) (s.regs 12) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 13) (s.regs 14) (s.regs 15) sig)
    (more : AnnexReg (fun x => p.readable x ∧ I x) s.mem (s.regs 21) (s.regs 22) (s.regs 23) annex)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 10 ≠ 0)
    (pc : s.pc = build)
    (frame : GoFrame p H ⟨s.regs 2, D, 136⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 152 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (room : buildCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Built p H ⟨s.regs 2, D, 136⟩ I s.mem s.regs key sig annex t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 128)] (buildCost H fee) s.mem t.mem)
      s := by
  unfold buildCost at room ⊢
  have code := tools.text
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 136⟩ (s.regs 27) I s.mem s.mem [(8, 128)] []
      0 s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have done {t : State} {cost : Nat} (le : cost ≤ parseCost H fee + H.charge 160)
      (locals : GoLocals writerAssert p H ⟨s.regs 2 - 88, D - 88, 224⟩ (s.regs 27) I s.mem s.mem
        buildArea [] cost t.mem) :
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 128)]
        (parseCost H fee + H.charge 160) s.mem t.mem :=
    (GoLocals.higher (k := 88) (a := ⟨s.regs 2, D, 136⟩) (area := [(8, 128)]) (l := [])
      (locals.weaken le) frame (by dsimp only; omega)).effect
  have top : s.regs 2 - 88 + 88 = s.regs 2 := BitVec.sub_add_cancel _ _
  refine .block (buildEnter code empty (by omega) pc rfl rfl rfl)
    fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
  have f := ht.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I s.mem x) : Linked p I t.mem x :=
    ⟨h.1, h.2.1, h.now f⟩
  refine (parseRun (D := D - 88) (key := key) (sig := sig)
    { tools.parse with
      texts := fun x mem => wide (tools.parse.texts x mem)
      type := ⟨tools.parse.type.1, tools.parse.type.2.1, tools.parse.type.now f⟩ }
    (by rw [t10, t11, t12]; exact keys.kept same fun _ => id)
    (by rw [t13, t14, t15]; exact sigs.kept same fun _ => id) short (by rw [t10]; exact full) ht.pc
    (by rw [ht.stack, ht.thread]
        exact (f.enter (d := D - 88) (top := 56) (Nat.le_refl _)
          (by change 56 ≤ 224; decide)).rebase)
    ht.locals.cached (by omega) (by rw [t1]; decide)
    (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, regs, effect⟩ => ?_
  have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [t13, t15] at regs
  unfold Built
  cases result : parsed key sig with
  | none =>
    rw [result] at regs
    refine RV64.Served.block (buildFail hu code regs (by field_mem) even)
      fun v ⟨vpc, v2, v27, v11, vm⟩ => .done ⟨⟨vpc, v2.trans top, v27⟩, v11, ?_⟩
    refine done (cost := 0 + parseCost H fee) (by omega) ?_
    rw [vm]
    exact hu.locals.forget (List.forall_mem_nil _)
  | some x =>
    obtain ⟨kind, body⟩ := x
    rw [result] at regs
    obtain ⟨u10, u11, u12, u13, u14⟩ := regs
    refine RV64.Served.block (buildAsk hu code u14 ⟨u10, u11, u12, u13⟩) fun v ⟨hv, v1, v10⟩ => ?_
    have base := tools.verify.hash
    refine hv.make base.texts .verifier (base.types .verifier) base.makes (by omega) v1
      (by decide) v10 (of_decide_eq_true rfl) (by
        change 0 + parseCost H fee + H.charge 160 ≤ _; omega)
      fun w o w10 align own free _ _ hw => ?_
    refine RV64.Served.block (buildFill hw code w10 own (align rfl) tools.verify.quiet even)
      fun x ⟨xpc, x2, x27, x10, x11, fill⟩ => .done ⟨⟨xpc, x2.trans top, x27⟩, ?_, ?_⟩
    · have locals := hw.locals.object own fill.writes
      have grown := (own _ (.head _)).1.own (C := writerAssert) (rs := [(o, 160)]) (.head _)
        fill.writes
      have mine := (own _ (.head _)).1.after grown.grown
      obtain ⟨rfl, le⟩ := parsed_body result
      simp only [x10]
      refine ⟨x11, ?_, fun j hj => (own _ (.head _)).2 j hj, ?_⟩
      · exact GoOwned.higher (k := 88) (a := ⟨s.regs 2, D, 136⟩) mine frame (by dsimp only; omega)
      exact built_record fill locals.frame.same mine.read (align rfl) keys (sigs.take 64 le) sigs
        more (full (parsed_full result)) (parsed_full result) rfl
    refine done (cost := 0 + parseCost H fee + H.charge 160) (by omega) ?_
    exact (hw.locals.object own fill.writes).forget (List.forall_mem_nil _)

/-- The tools of the Verify method also work with more inputs. -/
theorem VerifierTools.widen {A : StackArea} {J : Word → Prop} {m : Memory}
    (h : VerifierTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    VerifierTools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  { h with
    hash := h.hash.widen f
    texts := fun t mem => (h.texts t mem).widen f
    table := h.table.widen f
    annex := h.annex.widen (fun _ => .inl) f.same
    quiet := ⟨h.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (f.read (h.quiet.1.mono fun _ h => h.2)).trans h.quiet.2⟩ }

/-- The tools also work with more inputs. -/
theorem BuildTools.widen {A : StackArea} {J : Word → Prop} {m : Memory}
    (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) :
    BuildTools p lib H depth (fun x => I x ∨ J x) m e fee most where
  verify := h.verify.widen f
  parse := { h.parse with
    texts := fun t mem => (h.parse.texts t mem).widen f
    type := h.parse.type.widen f }
  text := h.text.widen f

/-- The tools stay valid while the inputs do. -/
theorem BuildTools.now {A : StackArea} {m : Memory}
    (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) : BuildTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

end BtcLean.Impl.ISA.RV64.Taproot
