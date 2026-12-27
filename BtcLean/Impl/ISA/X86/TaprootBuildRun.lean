import BtcLean.Impl.ISA.TaprootWitness
import BtcLean.Impl.ISA.X86.TaprootBuild
import BtcLean.Impl.ISA.X86.TaprootParseRun
import BtcLean.Impl.ISA.X86.TaprootVerify

/-!
  # The whole constructor of a Taproot verifier in btcd on x86-64

  This module joins newTaprootSigVerifier with the parse step and the
  allocator. The new record refers to the slices of the caller, and the caller
  can pass it to the Verify method as an input.

  Checked claims:
  * The constructor returns a record exactly if the parse step of the
    reference succeeds, and otherwise it returns an error.
  * The record describes the key, the signature without its hash type, the
    hash type and the arguments of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
  text : Linked p I start (build, btcdAMD64NewTaprootSigVerifier)

/-- The arguments of the signature hash among the arguments of the
constructor. -/
def argsOf (kind : UInt8) (r w : Nat → Word) : Args :=
  ⟨w 3, kind.toUInt32, r 9, r 10, w 0, w 1⟩

/-- The heap that the constructor takes at most. -/
def buildCost (H : GoHeap) (fee : Nat) : Nat := parseCost H fee + H.charge 160

/-- The result of the constructor. A record lies in a new object. -/
def Built (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (r w : Nat → Word) (key sig : List UInt8) (annex : Option (List UInt8)) (t : State)
    (sc : Word := 0) : Prop :=
  match parsed key sig with
  | some (kind, body) => t.regs 3 = 0 ∧ GoOwned p H a I (t.regs 0) 160 t.mem ∧
      (∀ j, j < 160 → ¬H.live start (t.regs 0 + word j)) ∧
      VerifierWith (fun x => p.readable x ∧ Among I [(t.regs 0, 160)] x) t.mem (t.regs 0)
        (argsOf kind r w) key body annex sc
  | none => t.regs 3 ≠ 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link ptr len cap o : Word}
  {D depth cost e fee most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {key sig body : List UInt8} {annex : Option (List UInt8)} {kind : UInt8} {r w : Nat → Word}

/-- The filled object describes the verifier. -/
theorem built_record {m first : Memory} (fill : Filled o 160 first (built kind ptr 64 cap r w) m)
    (frame : ∀ x, I x → m x = start x) (own : Span p.readable o 160) (align : o.toNat % 8 = 0)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start (r 0) (r 3) (r 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start ptr 64 cap body)
    (more : AnnexReg (fun x => p.readable x ∧ I x) start (w 4) (w 5) (w 6) annex)
    (full : key.length = 32 → r 0 ≠ 0)
    (whole : r 11 ≠ 0 → key.length = 32 ∧ ∃ w, SliceReg (fun x => p.readable x ∧ I x) start
      (r 7) (r 6) (r 8) w ∧ w.take 64 = body) :
    VerifierWith (fun x => p.readable x ∧ Among I [(o, 160)] x) m o (argsOf kind r w) key body
      annex (r 11) := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x h => frame x h.2
  have sub : ∀ x, (p.readable x ∧ I x) → p.readable x ∧ Among I [(o, 160)] x :=
    fun x h => ⟨h.1, .inl h.2⟩
  have first : readLE m o 8 = r 0 := by
    have := fill.holds (0, 8, r 0) (by field_mem)
    rwa [show o + word 0 = o from BitVec.add_zero _] at this
  have get (off : Nat) (x : Word) (mem : (off, 8, x) ∈ built kind ptr 64 cap r w) :
      readLE m (o + word off) 8 = x := fill.holds (off, 8, x) mem
  have shift (a b : Nat) (x : Word) (mem : (a + b, 8, x) ∈ built kind ptr 64 cap r w) :
      readLE m (o + word a + word b) 8 = x := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact get (a + b) x mem
  exact {
    aligned := align
    span := Among.span (r := (o, 160)) own (.head _)
    full := fun size => by rw [first]; exact full size
    key := (keys.kept same sub).at_ first (get 8 _ (by field_mem)) (get 16 _ (by field_mem))
    sig := (sigs.kept same sub).at_ (get 48 _ (by field_mem)) (shift 48 8 _ (by field_mem))
      (shift 48 16 _ (by field_mem))
    type := (fill.holds (72, 4, _) (by field_mem)).trans (by
      simp only [typeWord, argsOf, UInt8.toBitVec_toUInt32]
      bv_decide)
    cache := get 80 _ (by field_mem)
    whole := fun nonzero => by
      obtain ⟨size, w, slice, part⟩ := whole nonzero
      exact ⟨size, w, (slice.kept same sub).at_ (get 24 _ (by field_mem))
        (shift 24 8 _ (by field_mem)) (shift 24 16 _ (by field_mem)), part⟩
    hashes := get 88 _ (by field_mem)
    tx := get 96 _ (by field_mem)
    index := get 104 _ (by field_mem)
    plain := fun none => by
      subst none
      exact (get 112 _ (by field_mem)).trans more
    annex := fun a some => by
      subst some
      have ptr : readLE m (o + 112) 8 = w 4 := get 112 _ (by field_mem)
      exact ⟨by rw [ptr]; exact more.1, (more.2.kept same sub).at_ ptr
        (shift 112 8 _ (by field_mem)) (shift 112 16 _ (by field_mem))⟩
    prevs := get 136 _ (by field_mem)
    count := get 144 _ (by field_mem) }

/-- newTaprootSigVerifier returns the record of a verifier or an error. -/
theorem buildRunWith (tools : BuildTools p lib H depth I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 0) (s.regs 3) (s.regs 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 7) (s.regs 6) (s.regs 8) sig)
    (stack : Holds s.mem S (stacked w))
    (more : AnnexReg (fun x => p.readable x ∧ I x) s.mem (w 4) (w 5) (w 6) annex)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 0 ≠ 0)
    (call : Calls build link S g s)
    (frame : GoFrame p H ⟨S, D, 128⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : e + 176 ≤ D) (room : buildCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      Built p H ⟨S, D, 128⟩ I s.mem s.regs w key sig annex t (s.regs 11) ∧
      GoEffect p writerAssert H S [(S + 56, 72)] (buildCost H fee) s.mem t.mem) s := by
  unfold buildCost at room ⊢
  have user := tools.parse.user
  have code := tools.text
  have empty : GoLocals writerAssert p H ⟨S, D, 128⟩ g I s.mem s.mem [(56, 72)] (stacked w)
      0 s.mem := ⟨frame, .refl, stack, by simp [stacked], cached⟩
  have done {t : State} {cost : Nat} (le : cost ≤ parseCost H fee + H.charge 160)
      (locals : GoLocals writerAssert p H ⟨S - word 96, D - 96, 224⟩ g I s.mem s.mem
        buildArea [] cost t.mem) :
      GoEffect p writerAssert H S [(S + 56, 72)] (parseCost H fee + H.charge 160) s.mem t.mem :=
    (closed (k := 96) (T := 128) (area := [(56, 72)]) (locals.weaken le) frame (by omega)).effect
  have top : S - word 96 + 96 = S := BitVec.sub_add_cancel _ _
  refine .block (buildEnter user code empty (by omega) call)
    fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
  have f := ht.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
  have wide {x : Word × Array (BitVec 8)} (h : Linked p I s.mem x) : Linked p I t.mem x :=
    ⟨h.1, h.2.1, h.now f⟩
  refine (parseRun (D := D - 96) (key := key) (sig := sig)
    { tools.parse with
      texts := fun x mem => wide (tools.parse.texts x mem)
      type := ⟨tools.parse.type.1, tools.parse.type.2.1, tools.parse.type.now f⟩ }
    (by rw [t0, t3, t1]; exact keys.kept same fun _ => id)
    (by rw [t7, t6, t8]; exact sigs.kept same fun _ => id) short (by rw [t0]; exact full) ht.run
    (f.enter (d := D - 96) (top := 48) (Nat.le_refl _) (by change 48 ≤ 224; decide)).rebase
    ht.locals.cached (by omega)
    (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, regs, effect⟩ => ?_
  have effect : GoEffect p writerAssert H (S - word 96)
      (GoLocals.parts ⟨S - word 96, D - 96, 224⟩ [(0, 48)]) (parseCost H fee) t.mem u.mem := by
    rwa [show GoLocals.parts ⟨S - word 96, D - 96, 224⟩ [(0, 48)] = [(S - word 96, 48)] from
      congrArg (fun a => [(a, 48)]) (BitVec.add_zero _)]
  have hu : InBuild p H (S - word 96) g (D - 96) I s.mem s.mem (Runs (build + 95) (S - word 96) g)
      (saves link s.regs w) (0 + parseCost H fee) u :=
    ⟨back, ht.locals.step (os := []) (rs := [(0, 48)]) effect (fun _ no => by cases no)
      (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(0, 48)], r.1 + r.2 ≤ 224; decide)⟩
  rw [t7, t8] at regs
  unfold Built
  cases result : parsed key sig with
  | none =>
    rw [result] at regs
    refine Served.block (buildFail user hu code regs (by field_mem) call.canonical)
      fun v ⟨vr, v3, vm⟩ => .done ⟨top ▸ vr, v3, ?_⟩
    refine done (cost := 0 + parseCost H fee) (by omega) ?_
    rw [vm]
    exact hu.locals.forget (List.forall_mem_nil _)
  | some x =>
    obtain ⟨kind, body⟩ := x
    rw [result] at regs
    obtain ⟨u0, u3, u1, u7, u6⟩ := regs
    refine Served.block (buildAsk user hu code u6 (by omega) ⟨u0, u3, u1, u7⟩)
      fun v ⟨hv, v0⟩ => ?_
    have base := tools.verify.hash
    refine hv.make base.texts .verifier (base.types .verifier) base.makes (by omega)
      v0 (of_decide_eq_true rfl) (by
        change 0 + parseCost H fee + H.charge 160 ≤ _; omega)
      fun w' o w0 align own free _ _ hw => ?_
    refine Served.block (buildFill user hw code w0 own tools.verify.quiet call.canonical)
      fun x ⟨xr, x0, x3, fill⟩ => .done ⟨top ▸ xr, ?_, ?_⟩
    · have locals := hw.locals.object own fill.writes
      have grown := (own _ (.head _)).1.own (C := writerAssert) (rs := [(o, 160)]) (.head _)
        fill.writes
      have mine := (own _ (.head _)).1.after grown.grown
      obtain ⟨rfl, le⟩ := parsed_body result
      simp only [x0]
      refine ⟨x3, ?_, fun j hj => (own _ (.head _)).2 j hj, ?_⟩
      · exact GoOwned.higher (k := 96) (a := ⟨S, D, 128⟩) mine frame (by dsimp only; omega)
      exact built_record fill locals.frame.same mine.read (align rfl) keys (sigs.take 64 le) more
        full fun _ => ⟨parsed_full result, sig, sigs, rfl⟩
    refine done (cost := 0 + parseCost H fee + H.charge 160) (by omega) ?_
    exact (hw.locals.object own fill.writes).forget (List.forall_mem_nil _)

/-- newTaprootSigVerifier returns the record of a verifier or an error. The caller passes no
signature cache. -/
theorem buildRun (tools : BuildTools p lib H depth I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 0) (s.regs 3) (s.regs 1) key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem (s.regs 7) (s.regs 6) (s.regs 8) sig)
    (stack : Holds s.mem S (stacked w))
    (more : AnnexReg (fun x => p.readable x ∧ I x) s.mem (w 4) (w 5) (w 6) annex)
    (short : key.length ≤ most ∧ sig.length ≤ most) (full : key.length = 32 → s.regs 0 ≠ 0)
    (cache : s.regs 11 = 0) (call : Calls build link S g s)
    (frame : GoFrame p H ⟨S, D, 128⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : e + 176 ≤ D) (room : buildCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      Built p H ⟨S, D, 128⟩ I s.mem s.regs w key sig annex t ∧
      GoEffect p writerAssert H S [(S + 56, 72)] (buildCost H fee) s.mem t.mem) s :=
  (buildRunWith tools keys sigs stack more short full call frame cached deep room).mono
    fun t ⟨back, built, effect⟩ => ⟨back, by rw [cache] at built; exact built, effect⟩

/-- The tools of the verify method also work with more inputs. -/
theorem VerifierTools.widen {A : StackArea} {J : Word → Prop} {m : Memory}
    (h : VerifierTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    VerifierTools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  { h with
    hash := h.hash.widen f
    texts := fun t mem => (h.texts t mem).widen f
    table := h.table.widenX86 f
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
    type := h.parse.type.widenX86 f }
  text := h.text.widen f

/-- The tools stay valid while the inputs do. -/
theorem BuildTools.now {A : StackArea} {m : Memory}
    (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) : BuildTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

end BtcLean.Impl.ISA.X86.Taproot
