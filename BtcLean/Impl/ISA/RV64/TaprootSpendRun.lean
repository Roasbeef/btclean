import BtcLean.Impl.ISA.RV64.TaprootSpend

/-!
  # The Taproot key spend of btcd on RV64

  This module joins the key spend entry with the constructor and the Verify
  method. It states the result for one input of a transaction in memory,
  whose witness may end with an annex.

  Checked claims:
  * verifyTaprootKeySpend returns nil exactly if checkSchnorrSignature of
    Script accepts the signature under the witness program.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- The arguments of the signature hash among the arguments of the key spend
entry. -/
def spendArgs (kind : UInt8) (r : Nat → Word) : Args :=
  ⟨r 19, kind.toUInt32, r 16, r 17, r 8, r 9⟩

/-- The registers and the memory describe one key spend. -/
structure KeySpend (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (ctx : SpendContext) (witness : List (List UInt8)) (key sig : List UInt8) (most : Nat) :
    Prop where
  /-- The witness program. -/
  keyAt : SliceReg (fun x => p.readable x ∧ I x) m (r 10) (r 11) (r 12) key
  /-- The signature with its hash type. -/
  sigAt : SliceReg (fun x => p.readable x ∧ I x) m (r 13) (r 14) (r 15) sig
  /-- The services accept these lengths. -/
  short : key.length ≤ most ∧ sig.length ≤ most
  /-- A program of 32 bytes is not at address zero. -/
  full : key.length = 32 → r 10 ≠ 0
  /-- There is no signature cache. -/
  cache : r 20 = 0
  /-- The transaction. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ I x) m (r 16)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (r 16)
  /-- The index names an input. -/
  index : r 17 = word ctx.index ∧ ctx.index < TxRead.count m (r 16 + 8)
  /-- The memory holds the transaction of the context. -/
  body : ctx.tx.body = TxRead.body m (r 16)
  /-- The witness of the input. -/
  witnessAt : WitnessLast (fun x => p.readable x ∧ I x) m
    (TxRead.entry m (r 16 + 8) ctx.index) witness
  /-- The services accept the length of the annex. -/
  annex : ∀ a, annex? witness = some a → (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- The arguments of the signature hash for the hash type of the
  signature. -/
  given : ∀ kind body, parsed key sig = some (kind, body) →
    Given p I m (spendArgs kind r) kind ctx.index ctx.spentOutputs most

/-- The heap that the key spend entry takes at most. -/
def spendCost (H : GoHeap) (fee : Nat) (annex : Option (List UInt8)) : Nat :=
  buildCost H fee + verifyCost H fee annex + H.charge 24

variable {p : Permissions} {lib : Library} {H : GoHeap} {A : StackArea} {sp g link : Word}
  {D depth cost e fee most : Nat} {I J : Word → Prop} {start m : Memory} {s : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}
  {post : State → Prop}

/-- The tools also work with more inputs. -/
theorem BuildTools.widen (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) :
    BuildTools p lib H depth (fun x => I x ∨ J x) m e fee most where
  verify := { h.verify with
    hash := h.verify.hash.widen f
    texts := fun t mem => (h.verify.texts t mem).widen f
    table := h.verify.table.widen f
    quiet := ⟨h.verify.quiet.1.mono fun _ h => ⟨h.1, .inl h.2⟩,
      (f.read (h.verify.quiet.1.mono fun _ h => h.2)).trans h.verify.quiet.2⟩ }
  parse := { h.parse with
    texts := fun t mem => (h.parse.texts t mem).widen f
    type := h.parse.type.widen f }
  text := h.text.widen f

/-- The tools stay valid while the inputs do. -/
theorem BuildTools.now (h : BuildTools p lib H depth I start e fee most)
    (f : GoFrame p H A g I start m) : BuildTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The function finds the annex and reaches the constructor. -/
private theorem reach (code : Linked p I s.mem (spend, btcdRV64VerifyTaprootKeySpend))
    (args : KeySpend p I s.mem s.regs ctx witness key sig most)
    (h : GoLocals writerAssert p H ⟨s.regs 2, D, 112⟩ (s.regs 27) I s.mem s.mem [(8, 104)] [] 0
      s.mem) (deep : 288 ≤ D) (pc : s.pc = spend)
    (next : ∀ u, InSpend p H (s.regs 2 - word 160) (s.regs 27) (D - 160) I s.mem s.mem build
      [(0, 8, s.regs 1)] 0 u →
      Asks (fun x => p.readable x ∧ I x) s.mem s.regs u.regs (annex? witness) →
      Served p lib post u) : Served p lib post s := by
  refine .block (spendEnter code h deep pc rfl rfl rfl args.tx args.lined args.index args.witnessAt)
    fun t ⟨ht, keep, t5, t6⟩ => ?_
  by_cases two : 2 ≤ witness.length
  · rw [ite_eq_left two] at ht
    obtain ⟨bytes, last⟩ : ∃ bytes, witness.getLast? = some bytes := by
      cases list : witness.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at list; simp [list] at two
      | some bytes => exact ⟨bytes, rfl⟩
    refine .block (spendItem ht code keep t5 t6 (args.tx.input _ args.index.2)
      (args.lined.input _ args.index.2) args.witnessAt two last) fun u ⟨hu, keep, u5, u6⟩ => ?_
    by_cases empty : bytes = []
    · rw [ite_eq_left empty] at hu
      subst empty
      rw [annex_empty last] at next
      exact .block (spendClear hu code (.inr (.inr rfl)) keep) fun v ⟨hv, asks⟩ =>
        next v hv asks
    rw [ite_eq_right empty] at hu
    have pos := List.length_pos_iff.mpr empty
    rw [annex_item two last pos] at next
    exact .block (spendTag hu code keep u5 u6 (args.witnessAt.aligned two)
      (args.witnessAt.header two) (args.witnessAt.item bytes two last) pos
      (args.witnessAt.place bytes two last empty))
      fun v ⟨hv, asks⟩ => next v hv asks
  rw [ite_eq_right two] at ht
  rw [Script.Taproot.annex?_eq_none_of_length_lt_two (by omega)] at next
  exact .block (spendClear ht code (.inl rfl) keep) fun v ⟨hv, asks⟩ => next v hv asks

/-- verifyTaprootKeySpend returns nil exactly if Script accepts the
signature. -/
theorem spendRun (tools : BuildTools p lib H (D - 600) I s.mem e fee most)
    (code : Linked p I s.mem (spend, btcdRV64VerifyTaprootKeySpend))
    (args : KeySpend p I s.mem s.regs ctx witness key sig most) (pc : s.pc = spend)
    (frame : GoFrame p H ⟨s.regs 2, D, 112⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 688 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (room : spendCost H fee (annex? witness) ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (t.regs 10 = 0 ↔ ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 104)]
        (spendCost H fee (annex? witness)) s.mem t.mem) s := by
  unfold spendCost at room ⊢
  have empty : GoLocals writerAssert p H ⟨s.regs 2, D, 112⟩ (s.regs 27) I s.mem s.mem [(8, 104)] []
      0 s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have done {t : State} {cost : Nat}
      (le : cost ≤ buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24)
      (locals : GoLocals writerAssert p H ⟨s.regs 2 - 160, D - 160, 272⟩ (s.regs 27) I s.mem s.mem
        spendArea [] cost t.mem) :
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 104)]
        (buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24) s.mem t.mem :=
    (GoLocals.higher (k := 160) (a := ⟨s.regs 2, D, 112⟩) (area := [(8, 104)]) (l := [])
      (locals.weaken le) frame (by dsimp only; omega)).effect
  have top : s.regs 2 - 160 + 160 = s.regs 2 := BitVec.sub_add_cancel _ _
  rw [← accepts_iff]
  unfold accepts
  refine reach code args empty (by omega) pc fun t ht ⟨t1, keep, t19, t20, annexed⟩ => ?_
  have f := ht.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → t.mem x = s.mem x := fun x h => f.same x h.2
  have k (n : Nat) (low : 8 ≤ n := by decide) (high : n ≤ 18 := by decide) := keep n low high
  have more : AnnexReg (fun x => p.readable x ∧ I x) t.mem (t.regs 21) (t.regs 22) (t.regs 23)
      (annex? witness) := by
    revert annexed
    unfold AnnexReg
    split
    · exact fun h => ⟨h.1, h.2.kept same fun _ => id⟩
    exact id
  refine (buildRun (D := D - 160) (key := key) (sig := sig) (tools.now f)
    (by rw [k 10, k 11, k 12]; exact args.keyAt.kept same fun _ => id)
    (by rw [k 13, k 14, k 15]; exact args.sigAt.kept same fun _ => id) more args.short
    (by rw [k 10]; exact args.full) (by rw [t19]; exact args.cache) ht.pc
    (by rw [ht.stack, ht.thread]
        exact (f.enter (d := D - 160) (top := 136) (Nat.le_refl _)
          (by change 136 ≤ 272; decide)).rebase)
    ht.locals.cached (by omega) (by rw [t1]; decide)
    (by have := ht.locals.effect.grown.room; omega)).bind fun u ⟨back, built, effect⟩ => ?_
  have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  unfold Built at built
  cases result : parsed key sig with
  | none =>
    rw [result] at built
    refine RV64.Served.block (spendFail hu code built (.head _) even)
      fun v ⟨vpc, v2, v27, v10, vm⟩ => .done ⟨⟨vpc, v2.trans top, v27⟩, by simpa using v10, ?_⟩
    refine done (cost := 0 + buildCost H fee) (by omega) ?_
    rw [vm]
    exact hu.locals.forget (List.forall_mem_nil _)
  | some x =>
    obtain ⟨kind, body⟩ := x
    rw [result] at built
    obtain ⟨u11, own, free, record⟩ := built
    have base := hu.locals.frame
    have given := (args.given kind body result).kept (J := Among I [(u.regs 10, 160)]) base.same
      fun _ => .inl
    have same : argsOf kind t.regs = spendArgs kind s.regs := by
      rw [argsOf, spendArgs, t20, k 16, k 17, k 8, k 9]
    rw [same] at record
    refine RV64.Served.block (spendVerify hu code u11) fun v ⟨hv, v1, v10, vm⟩ => ?_
    have inner : GoFrame p H ⟨s.regs 2 - word 160, D - 160, 16⟩ (s.regs 27)
        (Among I [(u.regs 10, 160)]) u.mem u.mem :=
      (base.enter (d := D - 160) (top := 16) (Nat.le_refl _) (by change 16 ≤ 272; decide)).sources
        fun r mem => by
          obtain rfl := List.mem_singleton.mp mem
          have wide := base.enter (d := D - 160) (top := 136) (Nat.le_refl _)
            (by change 136 ≤ 272; decide)
          rw [ht.stack] at own
          exact (Source.owned own).enter wide (Nat.le_refl _) (by change 16 ≤ 136; decide)
    refine (methodRun (D := D - 160) (I := Among I [(u.regs 10, 160)])
      (v := spendArgs kind s.regs) (kind := kind) (i := ctx.index) (outs := ctx.spentOutputs)
      (tx := ctx.tx) (key := key) (sig := body) (annex := annex? witness)
      (e := e) (fee := fee) (most := most) (tools := by
        rw [vm, show D - 160 - 440 = D - 600 by omega]
        exact (tools.widen base).verify)
      (by rw [vm, v10]; exact record) (by rw [vm]; exact given)
      (by rw [vm]; exact args.body.trans (args.tx.body fun x mem => base.same x mem.2).symm)
      args.annex ⟨args.short.1, by
        obtain ⟨rfl, -⟩ := parsed_body result
        rw [List.length_take]
        have := args.short.2
        omega⟩ hv.pc
      (by rw [hv.stack, hv.thread, vm]; exact inner) hv.locals.cached (by omega)
      (by rw [v1]; decide) (by have := hv.locals.effect.grown.room; omega)).bind
      fun w ⟨back, bit, effect⟩ => ?_
    have hw := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    dsimp only
    cases valid : verdict ctx.spentOutputs ctx.tx ctx.index kind (annex? witness) key body with
    | true =>
      rw [valid] at bit
      refine RV64.Served.block (spendGood hw code (by simpa using bit) (.head _) even)
        fun x ⟨xpc, x2, x27, x10, xm⟩ => .done ⟨⟨xpc, x2.trans top, x27⟩, by simp [x10], ?_⟩
      refine done (cost := 0 + buildCost H fee + verifyCost H fee (annex? witness)) (by omega) ?_
      rw [xm]
      exact hw.locals.forget (List.forall_mem_nil _)
    | false =>
      rw [valid] at bit
      refine RV64.Served.block (spendError hw code (by simpa using bit))
        fun x ⟨hx, x1, x10, x11⟩ => ?_
      refine hx.convert (tools.parse.texts _ (by simp)) (tools.parse.texts _ (by simp))
        tools.parse.type tools.parse.errors (by omega) x1 (by decide) x10 x11 (by decide)
        (by decide) (by decide) (of_decide_eq_true rfl) (by decide) (by omega) fun y hy => ?_
      refine RV64.Served.block (spendLeave hy code (.head _) even)
        fun z ⟨zpc, z2, z27, z10, zm⟩ => .done ⟨⟨zpc, z2.trans top, z27⟩, by simpa using z10, ?_⟩
      refine done (cost := 0 + buildCost H fee + verifyCost H fee (annex? witness) + H.charge 24)
        (by omega) ?_
      rw [zm]
      exact hy.locals.forget (List.forall_mem_nil _)

end BtcLean.Impl.ISA.RV64.Taproot
