import BtcLean.Impl.ISA.X86.TaprootSpend

/-!
  # The Taproot key spend of btcd on x86-64

  This module joins the key spend entry with the constructor and the Verify
  method. It states the result for one input of a transaction in memory,
  whose witness may end with an annex.

  Checked claims:
  * verifyTaprootKeySpend returns nil exactly if checkSchnorrSignature of
    Script accepts the signature under the witness program.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- The arguments of the signature hash among the arguments of the key spend
entry. The caller passes the words `w` on the stack. -/
def spendArgs (kind : UInt8) (r w : Nat → Word) : Args :=
  ⟨r 11, kind.toUInt32, r 9, r 10, w 0, w 1⟩

/-- The registers, the stack words and the memory describe one key spend. -/
structure KeySpend (p : Permissions) (I : Word → Prop) (m : Memory) (r w : Nat → Word)
    (ctx : SpendContext) (witness : List (List UInt8)) (key sig : List UInt8) (most : Nat) :
    Prop where
  /-- The witness program. -/
  keyAt : SliceReg (fun x => p.readable x ∧ I x) m (r 0) (r 3) (r 1) key
  /-- The signature with its hash type. -/
  sigAt : SliceReg (fun x => p.readable x ∧ I x) m (r 7) (r 6) (r 8) sig
  /-- The services accept these lengths. -/
  short : key.length ≤ most ∧ sig.length ≤ most
  /-- A program of 32 bytes is not at address zero. -/
  full : key.length = 32 → r 0 ≠ 0
  /-- There is no signature cache. -/
  cache : w 3 = 0
  /-- The transaction. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ I x) m (r 9)
  /-- The index names an input. -/
  index : r 10 = word ctx.index ∧ ctx.index < TxRead.count m (r 9 + 8)
  /-- The memory holds the transaction of the context. -/
  body : ctx.tx.body = TxRead.body m (r 9)
  /-- The witness of the input. -/
  witnessAt : WitnessLast (fun x => p.readable x ∧ I x) m
    (TxRead.entry m (r 9 + 8) ctx.index) witness
  /-- The services accept the length of the annex. -/
  annex : ∀ a, annex? witness = some a → (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- The arguments of the signature hash for the hash type of the
  signature. -/
  given : ∀ kind body, parsed key sig = some (kind, body) →
    Given p I m (spendArgs kind r w) kind ctx.index ctx.spentOutputs most

/-- The heap that the key spend entry takes at most. -/
def spendCost (H : GoHeap) (fee : Nat) (annex : Option (List UInt8)) : Nat :=
  buildCost H fee + verifyCost H fee annex + H.charge 24

variable {p : Permissions} {lib : Library} {H : GoHeap} {A : StackArea} {S sp g link : Word}
  {D depth cost e fee most : Nat} {I J : Word → Prop} {start m : Memory} {s : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}
  {post : State → Prop} {w : Nat → Word}

/-- The tools also work with more inputs. -/
theorem BuildTools.widen (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) :
    BuildTools p lib H depth (fun x => I x ∨ J x) m e fee most where
  verify := { h.verify with
    hash := h.verify.hash.widen f
    texts := fun t mem => (h.verify.texts t mem).widen f
    table := h.verify.table.widenX86 f
    quiet := ⟨h.verify.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (f.read (h.verify.quiet.1.mono fun _ h => h.2)).trans h.verify.quiet.2⟩ }
  parse := { h.parse with
    texts := fun t mem => (h.parse.texts t mem).widen f
    type := h.parse.type.widenX86 f }
  text := h.text.widen f

/-- The tools stay valid while the inputs do. -/
theorem BuildTools.now (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) : BuildTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The state at the call of the constructor. -/
private abbrev Reached (p : Permissions) (H : GoHeap) (S g link : Word) (D : Nat) (I : Word → Prop)
    (start : Memory) (r w : Nat → Word) (annex : Option (List UInt8)) (u : State) : Prop :=
  ∃ ptr len cap, InSpend p H (S - word 168) g (D - 168) I start start
      (Calls build (spend + 205) (S - word 168) g)
      (stacked (pushes r w ptr len cap) ++ holding link w) 0 u ∧
    (∀ k ∈ [0, 1, 3, 6, 7, 8, 9, 10], u.regs k = r k) ∧ u.regs 11 = w 3 ∧
    AnnexReg (fun x => p.readable x ∧ I x) start ptr len cap annex

/-- The function finds the annex and reaches the constructor. -/
private theorem reach (user : Canonical p)
    (code : Linked p I s.mem (spend, btcdAMD64VerifyTaprootKeySpend))
    (args : KeySpend p I s.mem s.regs w ctx witness key sig most)
    (h : GoLocals writerAssert p H ⟨S, D, 104⟩ g I s.mem s.mem [(32, 72)] (handed w) 0 s.mem)
    (deep : 176 ≤ D) (call : Calls spend link S g s)
    (next : ∀ u, Reached p H S g link D I s.mem s.regs w (annex? witness) u →
      Served p lib post u) : Served p lib post s := by
  have push {t : State} (ht : InSpend p H (S - word 168) g (D - 168) I s.mem s.mem
      (Runs (spend + 134) (S - word 168) g) (holding link w) 0 t) (keep : KeepsArgs s.regs t.regs)
      (annexed : AnnexReg (fun x => p.readable x ∧ I x) s.mem (t.regs 2) (t.regs 13) (t.regs 15)
        (annex? witness)) : Served p lib post t :=
    .block (spendPush user ht code keep (by omega)) fun u ⟨hu, keep, u11⟩ =>
      next u ⟨_, _, _, hu, keep, u11, annexed⟩
  refine .block (spendEnter user code h deep call args.tx args.index args.witnessAt)
    fun t ⟨ht, keep, t2, t12⟩ => ?_
  by_cases two : 2 ≤ witness.length
  · rw [ite_eq_left two] at ht
    obtain ⟨bytes, last⟩ : ∃ bytes, witness.getLast? = some bytes := by
      cases list : witness.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at list; simp [list] at two
      | some bytes => exact ⟨bytes, rfl⟩
    refine .block (spendItem user ht code keep t2 t12 (args.tx.input _ args.index.2)
      args.witnessAt two last) fun u ⟨hu, keep, u2, u13, u15⟩ => ?_
    by_cases empty : bytes = []
    · rw [ite_eq_left empty] at hu
      subst empty
      rw [annex_empty last] at push
      exact .block (spendClear hu code (.inr (.inr rfl)) keep) fun v ⟨hv, keep, annexed⟩ =>
        push hv keep annexed
    rw [ite_eq_right empty] at hu
    have pos := List.length_pos_iff.mpr empty
    rw [annex_item two last pos] at push
    exact .block (spendTag user hu code keep u2 u13 u15 (args.witnessAt.item bytes two last) pos
      (args.witnessAt.place bytes two last empty)) fun v ⟨hv, keep, annexed⟩ =>
        push hv keep annexed
  rw [ite_eq_right two] at ht
  rw [Script.Taproot.annex?_eq_none_of_length_lt_two (by omega)] at push
  exact .block (spendClear ht code (.inl rfl) keep) fun v ⟨hv, keep, annexed⟩ =>
    push hv keep annexed

/-- One word at the stack pointer is a part of the frame. -/
private theorem part_zero (n : Nat) (a : StackArea) :
    GoLocals.parts a [(0, n)] = [(a.sp, n)] := congrArg (fun x => [(x, n)]) (BitVec.add_zero a.sp)

/-- verifyTaprootKeySpend returns nil exactly if Script accepts the
signature. -/
theorem spendRun (tools : BuildTools p lib H (D - 616) I s.mem e fee most)
    (code : Linked p I s.mem (spend, btcdAMD64VerifyTaprootKeySpend))
    (args : KeySpend p I s.mem s.regs w ctx witness key sig most)
    (stack : Holds s.mem S (handed w)) (call : Calls spend link S g s)
    (frame : GoFrame p H ⟨S, D, 104⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 16 ≤ e ∧ e + 720 ≤ D) (room : spendCost H fee (annex? witness) ≤ H.room s.mem) :
    Served p lib (fun t => Runs link S g t ∧
      (t.regs 0 = 0 ↔ ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) ∧
      GoEffect p writerAssert H S [(S + 32, 72)] (spendCost H fee (annex? witness)) s.mem
        t.mem) s := by
  unfold spendCost at room ⊢
  have user := tools.parse.user
  have canonical := call.canonical
  have empty : GoLocals writerAssert p H ⟨S, D, 104⟩ g I s.mem s.mem [(32, 72)] (handed w)
      0 s.mem := ⟨frame, .refl, stack, by simp [handed], cached⟩
  have done {t : State} {cost : Nat}
      (le : cost ≤ buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24)
      (locals : GoLocals writerAssert p H ⟨S - word 168, D - 168, 272⟩ g I s.mem s.mem
        spendArea [] cost t.mem) :
      GoEffect p writerAssert H S [(S + 32, 72)]
        (buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24) s.mem t.mem :=
    (closed (k := 168) (T := 104) (area := [(32, 72)]) (locals.weaken le) frame (by omega)).effect
  have top : S - word 168 + 168 = S := BitVec.sub_add_cancel _ _
  rw [← accepts_iff]
  unfold accepts
  refine reach user code args empty (by omega) call
    fun t ⟨ptr, len, cap, ht, keep, t11, annexed⟩ => ?_
  have f := ht.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
  have k (n : Nat) (mem : n ∈ [0, 1, 3, 6, 7, 8, 9, 10] := by decide) := keep n mem
  have more : AnnexReg (fun x => p.readable x ∧ I x) t.mem ptr len cap (annex? witness) := by
    revert annexed
    unfold AnnexReg
    split
    · exact fun h => ⟨h.1, h.2.kept same fun _ => id⟩
    exact id
  refine (buildRun (D := D - 168) (key := key) (sig := sig) (w := pushes s.regs w ptr len cap)
    (tools.now f)
    (by rw [k 0, k 3, k 1]; exact args.keyAt.kept same fun _ => id)
    (by rw [k 7, k 6, k 8]; exact args.sigAt.kept same fun _ => id)
    (fun f mem => ht.locals.holds f (List.mem_append_left _ mem)) more args.short
    (by rw [k 0]; exact args.full) (by rw [t11]; exact args.cache) ht.run
    (f.enter (d := D - 168) (top := 128) (Nat.le_refl _) (by change 128 ≤ 272; decide)).rebase
    ht.locals.cached (by omega)
    (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, built, effect⟩ => ?_
  have hu : InSpend p H (S - word 168) g (D - 168) I s.mem s.mem
      (Runs (spend + 205) (S - word 168) g) (holding link w) (0 + buildCost H fee) u :=
    ⟨back, (ht.locals.forget fun _ mem => List.mem_append_right _ mem).step (os := [])
      (rs := [(56, 72)]) effect (fun _ no => by cases no)
      (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(56, 72)], r.1 + r.2 ≤ 272; decide)⟩
  unfold Built at built
  cases result : parsed key sig with
  | none =>
    rw [result] at built
    refine Served.block (spendFail user hu code built (by field_mem) canonical)
      fun v ⟨vr, v0, vm⟩ => .done ⟨top ▸ vr, by simpa using v0, ?_⟩
    refine done (cost := 0 + buildCost H fee) (by omega) ?_
    rw [vm]
    exact hu.locals.forget (List.forall_mem_nil _)
  | some x =>
    obtain ⟨kind, body⟩ := x
    rw [result] at built
    obtain ⟨u3, own, free, record⟩ := built
    have base := hu.locals.frame
    have same : argsOf kind t.regs (pushes s.regs w ptr len cap) = spendArgs kind s.regs w := by
      rw [argsOf, spendArgs, k 9, k 10]
      rfl
    rw [same] at record
    refine Served.block (spendVerify user hu code u3 (by omega)) fun v ⟨hv, v0, vm⟩ => ?_
    have next := hv.locals.frame
    have given := (args.given kind body result).kept (J := Among I [(u.regs 0, 160)]) next.same
      fun _ => .inl
    have source : GoFrame p H ⟨S - word 168, D - 168, 128⟩ g (Among I [(u.regs 0, 160)]) u.mem
        u.mem :=
      (base.enter (d := D - 168) (top := 128) (Nat.le_refl _) (by change 128 ≤ 272; decide)).sources
        fun r mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact .owned own
    have pushed : GoFrame p H ⟨S - word 168, D - 168, 128⟩ g (Among I [(u.regs 0, 160)]) u.mem
        v.mem := by
      rw [vm]
      exact source.push (by omega)
    refine (methodRun (D := D - 168) (I := Among I [(u.regs 0, 160)])
      (v := spendArgs kind s.regs w) (kind := kind) (i := ctx.index) (outs := ctx.spentOutputs)
      (tx := ctx.tx) (key := key) (sig := body) (annex := annex? witness)
      (e := e) (fee := fee) (most := most) (tools := by
        rw [show D - 168 - 448 = D - 616 by omega]
        exact (tools.widen next).verify)
      (by rw [v0]; exact record.kept fun x h => pushed.same x h.2) given
      (args.body.trans (args.tx.body fun x mem => next.same x mem.2).symm)
      args.annex ⟨args.short.1, by
        obtain ⟨rfl, -⟩ := parsed_body result
        rw [List.length_take]
        have := args.short.2
        omega⟩ hv.run
      (pushed.enter (d := D - 168) (top := 8) (Nat.le_refl _) (by change 8 ≤ 128; decide)).rebase
      hv.locals.cached (by omega) (by have := hv.locals.effect.grown.room; omega)).bind
      fun x ⟨back, bit, effect⟩ => ?_
    rw [← part_zero 8 ⟨S - word 168, D - 168, 272⟩] at effect
    have hx : InSpend p H (S - word 168) g (D - 168) I s.mem s.mem
        (Runs (spend + 215) (S - word 168) g) (holding link w)
        (0 + buildCost H fee + verifyCost H fee (annex? witness)) x :=
      ⟨back, hv.locals.step (os := []) (rs := [(0, 8)]) effect (fun _ no => by cases no)
        (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(0, 8)], r.1 + r.2 ≤ 272; decide)⟩
    dsimp only
    cases valid : verdict ctx.spentOutputs ctx.tx ctx.index kind (annex? witness) key body with
    | true =>
      rw [valid] at bit
      refine Served.block (spendGood user hx code (by simpa using bit) (by field_mem) canonical)
        fun y ⟨yr, y0, ym⟩ => .done ⟨top ▸ yr, by simp [y0], ?_⟩
      refine done (cost := 0 + buildCost H fee + verifyCost H fee (annex? witness)) (by omega) ?_
      rw [ym]
      exact hx.locals.forget (List.forall_mem_nil _)
    | false =>
      rw [valid] at bit
      refine Served.block (spendError user (hx.forget (l' := [(160, 8, link)]) (by simp)) code
        (by simpa using bit) (by omega)) fun y ⟨hy, y0, y3⟩ => ?_
      refine hy.convert (tools.parse.texts _ (by simp)) tools.parse.type tools.parse.errors
        (by omega) y0 y3 (by decide) (by decide) (of_decide_eq_true rfl) (by decide) (by omega)
        fun z hz => ?_
      refine Served.block (spendLeave user hz code (.head _) canonical)
        fun a ⟨ar, a0, am⟩ => .done ⟨top ▸ ar, by simpa using a0, ?_⟩
      refine done (cost := 0 + buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24)
        (by omega) ?_
      rw [am]
      exact hz.locals.forget (List.forall_mem_nil _)

end BtcLean.Impl.ISA.X86.Taproot
