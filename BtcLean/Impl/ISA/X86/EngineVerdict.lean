import BtcLean.Impl.ISA.RedeemPush
import BtcLean.Impl.ISA.X86.EngineCalled
import BtcLean.Impl.ISA.X86.EngineCaller
import BtcLean.Impl.ISA.X86.LoopRedeemRun
import BtcLean.Impl.ISA.X86.LoopSpendCheck

/-!
  # The verdict of btcd's NewEngine and Execute on x86-64

  Checked claims: NewEngine returns an engine, and Execute on this engine returns
  a nil error exactly when the Script rule accepts the spend. `redeems` is the
  theorem for P2SH spends with any redeem script, and `spends` is the theorem for
  spends in which neither the P2SH rule nor the witness rule takes part.
  `spendsBy` and `redeemsBy` are these theorems with a signature cache of the
  caller, for which CheckSignature meets its contract.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Bare Fees LoopImage Prices RedeemInputs SpendInputs
  execute_bare_spend execute_bare_spendBy execute_scriptHash_spend
  execute_scriptHash_spendBy redeemJob spendJob taken)
open BtcLean.Script
open BtcLean.Serialize

/-- Execute has returned to its caller with the verdict `ok`. A nil error is a
zero word. -/
def Judged (old ra : Word) (ok : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = old + 208 ∧ (t.regs 0 == 0) = ok

/-- What the linked program and the runtime provide for Execute. One opcode takes
at most `base` bytes from the heap, or `F` bytes with its error, and it needs
`need` bytes of the stack. -/
structure Supplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need : Nat) : Prop where
  /-- The program and its constants. -/
  image : LoopImage p I m
  /-- The functions outside the proof. -/
  runtime : Loop.Runtime p lib H f
  /-- The bounds for one opcode. -/
  price : ∀ j : Job, j.p = p → j.H = H →
    (∀ J heap, j.extra J heap → Spend.TxRead.body heap (j.pl.vm + 8) = body) →
    j.ctx.script.length ≤ 10000 → need ≤ j.need → base ≤ j.fee → Prices j f
  /-- An error with its message. -/
  more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F
  /-- The stack is large enough. -/
  deep : need + 504 ≤ a.depth

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room : Nat} {sig pk : List UInt8} {flags : Script.Flags} {ctx : SpendContext}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
  {lib : Library} {fee : Fees} {base F need spare c : Nat} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {hash : Bool} {s : State} {g : Option ProgramWords}
  {o : Word × Word} {x : Word} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The first script that is not empty. -/
theorem given_first (script cap : Word) (r : Nat → Word) :
    nextIndex (given sig pk script cap r) 0 2 = if sig = [] then 1 else 0 := by
  by_cases nil : sig = [] <;> simp [nextIndex, given, nil]

/-- The inputs of NewEngine are inputs of Execute, with the same values. -/
theorem Rested.carry (ret : Rested hash I vm pair main alt r x m at_.script
    (word sig.length) at_.cap s g o) (wide : ∀ x, I x → J x) :
    ∀ x, I x → taken vm pair J x ∧ s.mem x = m x :=
  fun x mem => ⟨.inl (wide x mem), ret.same x mem⟩

namespace EngineBase

variable (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
include h

/-- The engine and its inputs hold the spend, with the signature cache of the
caller. The inputs `K` of Execute are any that cover it. If `C` allows the cache
for all inputs and memories that keep the inputs `I` of NewEngine and their
bytes, then so do the facts. -/
theorem facts_inBy {K : Word → Prop} (image : LoopImage p I m)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Loop.Covers vm pair I K) (pl : Place)
    (at₁ : pl.vm = vm) (at₂ : pl.table = pair) (two : pl.count = 2)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc) :
    SpendInputs p ctx pl (given sig pk at_.script at_.cap r) K s.mem
      (bif hash then 1 else 0) sc C where
  image := image.steady fun x mem => ⟨cover.old x mem, ret.same x mem⟩
  spend := by
    rw [at₁]
    exact h.spending_in ret arrival cover
  entry k lt := by
    rw [at₂]
    exact h.listed_in ret arrival cover k (two ▸ lt)
  cache L heap keep := held L heap fun x mem =>
    ⟨(keep x (cover.old x mem)).1, (keep x (cover.old x mem)).2.trans (ret.same x mem)⟩

/-- The engine and its inputs hold the spend. The inputs `K` of Execute are any that cover it. -/
theorem facts_in {K : Word → Prop} (image : LoopImage p I m)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Loop.Covers vm pair I K) (pl : Place)
    (at₁ : pl.vm = vm) (at₂ : pl.table = pair) (two : pl.count = 2) :
    SpendInputs p ctx pl (given sig pk at_.script at_.cap r) K s.mem
      (bif hash then 1 else 0) sc fun _ _ x => x = sc :=
  h.facts_inBy image ret arrival cover pl at₁ at₂ two fun _ _ _ => rfl

/-- The engine and its inputs hold the spend, with the signature cache of the
caller, if `C` allows it for all inputs and memories that keep the inputs `I` of
NewEngine and their bytes. -/
theorem factsBy (image : LoopImage p I m)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) (pl : Place)
    (at₁ : pl.vm = vm) (at₂ : pl.table = pair) (two : pl.count = 2)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc) :
    SpendInputs p ctx pl (given sig pk at_.script at_.cap r) (taken vm pair J) s.mem
      (bif hash then 1 else 0) sc C :=
  h.facts_inBy image ret arrival (Loop.taken_covers wide) pl at₁ at₂ two held

/-- The engine and its inputs hold the spend. -/
theorem facts (image : LoopImage p I m)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) (pl : Place)
    (at₁ : pl.vm = vm) (at₂ : pl.table = pair) (two : pl.count = 2) :
    SpendInputs p ctx pl (given sig pk at_.script at_.cap r) (taken vm pair J) s.mem
      (bif hash then 1 else 0) sc fun _ _ x => x = sc :=
  h.facts_in image ret arrival (Loop.taken_covers wide) pl at₁ at₂ two

/-- Both scripts are short and parse. -/
theorem given_good (k : Nat) :
    (given sig pk at_.script at_.cap r k).1.length ≤ 10000 ∧
      Spend.Parses (given sig pk at_.script at_.cap r k).1 := by
  unfold given
  split
  · exact ⟨h.short.1, h.unlocking.valid⟩
  · exact ⟨h.short.2, h.locking.valid⟩

/-- The heap has room for the first script that is not empty. -/
theorem enough (room : 10000 * F + spare ≤ H.room s.mem) (k : Nat) :
    (given sig pk at_.script at_.cap r k).1.length * F + spare ≤ H.room s.mem :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right F (h.given_good k).1) spare).trans room

/-- Execute's call spares the engine. -/
theorem spares (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem)
    (top : s.regs 4 = old + 208) (off n : Nat) (fits : off + n ≤ 440) :
    readLE (invoke s ra).mem (vm + word off) n = readLE s.mem (vm + word off) n :=
  Spend.TxRead.Spans.keep (P := a.Off) (h.call_off arrival top)
    (arrival.engine.off.field off n fits)

/-- The return of Execute. -/
theorem judged {ok : Bool} {t : State} (run : Runs ra (a.sp + word 64) (r 14) t)
    (verdict : t.regs 0 = 0 ↔ ok = true) : Judged old ra ok t := by
  refine ⟨run.pc, run.stack.trans ?_, ?_⟩
  · rw [h.area.1]
    simp only [word]
    bv_omega
  · cases ok <;> simp_all

end EngineBase

/-- For every P2SH spend with a push-only input script, NewEngine returns an engine,
and Execute agrees with the full Script check. Under the witness rule the witness
must be empty, and the last push must not be a witness program. The caller passes
the signature cache `sc`. `C` allows it for all inputs and memories that keep the
inputs `I` and their bytes, and CheckSignature meets its contract for the caches
that `C` allows. -/
theorem EngineCaller.redeemsBy
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (grows : PayToHash.Grows p lib H fee.stack) (image : PayToHash.Image p I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (push : isPushOnly sig = true) (lock : isPayToScriptHash pk = true)
    (active : flags.p2sh = true)
    (plain : flags.witness = true → tx.inputWitness i = [] ∧
      witnessProgram? (FinalData.last sig).data = none ∧ RedeemStack p live respond m r f old fs)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    ∃ vm pair main alt s, Built true p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have marked : (flags.p2sh && isPayToScriptHash pk) = true := by rw [active, lock]; rfl
  have some' : pk ≠ [] := fun nil => by rw [nil] at lock; exact absurd lock (by decide)
  have legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        sig [] = .ok (redeem :: rest) → witnessProgram? redeem = none := by
    cases on : flags.witness with
    | false => exact .inl rfl
    | true => exact .inr ⟨(plain on).1, fun _ _ ok =>
        (redeem_program h.short.1 push ok).trans (plain on).2.1⟩
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns (.inr some')
    (fun _ => ⟨push, fun on => (plain on).2⟩)
    (fun on => ⟨scriptHash_plain lock, (plain on).1⟩)
  obtain ⟨arrival, room⟩ := h.later vm pair main alt s none ret
  rw [marked] at ret
  have rested := h.rested ret.done
  have top : s.regs 4 = old + 208 := by
    rw [rested.top, h.top]
    bv_omega
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  have ready := h.called (k := if sig = [] then 1 else 0) (fee := F) (need := need + 248)
    (grow := 0) (sign := 0)
    (extra := fun K heap => RedeemInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ (given sig pk at_.script at_.cap r) K heap sc C)
    (steady := fun _ _ _ _ h same => h.steady same) (spare := spare) rested arrival
    (fun _ h => h)
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) rfl g.deep ?_
    ⟨h.factsBy g.image rested arrival (fun _ h => h) _ rfl rfl rfl held,
      image.steady (rested.carry fun _ h => h)⟩ (.inl rfl)
  · refine (execute_scriptHash_spendBy (base := base) (sc := sc) (C := C) (F := F) (need := need)
      (c := c) (S := given sig pk at_.script at_.cap r)
      (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
      (w := opening a r vm pair I spare) g.runtime grows rfl rfl rfl ?_ g.more copy ordered selected
      spent left right h.short.1 push lock active legacy ⟨rfl, rfl⟩ h.area.2 rich
      ((given_first at_.script at_.cap r).symm ▸ ready) ?_ ?_ checks).mono fun t done => ?_
    · refine fun pl' script at₁ small => g.price _ rfl rfl (fun J heap h => ?_) small le_rfl le_rfl
      have := h.inputs.spend.body
      rw [← at₁] at this
      exact this.symm
    · exact (h.spares arrival top 392 8 (by decide)).trans rested.pointer
    · refine (h.spares arrival top 144 8 (by decide)).trans ?_
      exact (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
        rested.headers.1.2.2
    · exact h.judged done.run done.verdict
  exact h.enough room _

/-- For every P2SH spend with a push-only input script, NewEngine returns an engine,
and Execute agrees with the full Script check. Under the witness rule the witness
must be empty, and the last push must not be a witness program. -/
theorem EngineCaller.redeems
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (grows : PayToHash.Grows p lib H fee.stack) (image : PayToHash.Image p I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (push : isPushOnly sig = true) (lock : isPayToScriptHash pk = true)
    (active : flags.p2sh = true)
    (plain : flags.witness = true → tx.inputWitness i = [] ∧
      witnessProgram? (FinalData.last sig).data = none ∧ RedeemStack p live respond m r f old fs) :
    ∃ vm pair main alt s, Built true p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.redeemsBy (C := fun _ _ x => x = 0) g grows image copy rich ordered selected spent left right
    push lock active plain (fun _ _ _ => rfl) fun K heap _ => (g.runtime.signing K heap).checks

/-- For every spend in which neither the P2SH rule nor the witness rule takes
part, NewEngine returns an engine, and Execute agrees with the full Script check.
The caller passes the signature cache `sc`. `C` allows it for all inputs and
memories that keep the inputs `I` and their bytes, and CheckSignature meets its
contract for the caches that `C` allows. -/
theorem EngineCaller.spendsBy
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (rich : 10000 * F + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (some' : sig ≠ [] ∨ pk ≠ []) (bare : Bare flags pk (tx.inputWitness i))
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have marked : (flags.p2sh && isPayToScriptHash pk) = false := by
    rcases bare.1 with off | off <;> simp [off]
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns some'
    (fun on => absurd (marked.symm.trans on) (by decide))
    (fun on => bare.2.resolve_left fun off => absurd (off.symm.trans on) (by decide))
  obtain ⟨arrival, room⟩ := h.later vm pair main alt s none ret
  rw [marked] at ret
  have rested := h.rested ret.done
  have top : s.regs 4 = old + 208 := by
    rw [rested.top, h.top]
    bv_omega
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  have ready := h.called (k := if sig = [] then 1 else 0) (fee := F) (need := need + 248)
    (grow := 0) (sign := 0)
    (extra := fun K heap => SpendInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ (given sig pk at_.script at_.cap r) K heap 0 sc C)
    (steady := fun _ _ _ _ h same => h.steady same) (spare := spare) rested arrival
    (fun _ h => h)
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) rfl g.deep ?_
    (h.factsBy g.image rested arrival (fun _ h => h) _ rfl rfl rfl held) (.inl rfl)
  · refine (execute_bare_spendBy (base := base) (sc := sc) (C := C) (F := F) (need := need)
      (S := given sig pk at_.script at_.cap r) (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
      (w := opening a r vm pair I spare) g.runtime rfl rfl rfl (fun k lt => ?_) g.more (fun k lt =>
        ?_)
      (fun one => some'.resolve_left (not_not_intro one)) h.short ordered selected
      spent left right bare ⟨rfl, rfl⟩ h.area.2 ?_
      ((given_first at_.script at_.cap r).symm ▸ ready) ?_ checks).mono fun t done => ?_
    · exact g.price _ rfl rfl (fun J heap h => (SpendInputs.spend h).body.symm)
        (h.given_good k).1 le_rfl le_rfl
    · exact (h.given_good k).2
    · rw [given_first]
      have one : budget (given sig pk at_.script at_.cap r) F (H.charge 24)
          ((if sig = [] then 1 else 0) + 1) 2 ≤ pk.length * F + H.charge 24 + 0 :=
        (budget_le (Nat.le_add_left 1 _)).trans (budget_cons (by decide)).le
      have two := Nat.mul_le_mul_right F h.short.2
      change _ ≤ spare
      omega
    · exact (h.spares arrival top 392 8 (by decide)).trans rested.pointer
    · exact h.judged done.run done.verdict
  exact h.enough room _

/-- For every spend in which neither the P2SH rule nor the witness rule takes
part, NewEngine returns an engine, and Execute agrees with the full Script check. -/
theorem EngineCaller.spends
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (rich : 10000 * F + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (some' : sig ≠ [] ∨ pk ≠ []) (bare : Bare flags pk (tx.inputWitness i)) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.spendsBy (C := fun _ _ x => x = 0) g rich ordered selected spent left right some' bare
    (fun _ _ _ => rfl) fun K heap _ => (g.runtime.signing K heap).checks

end BtcLean.Impl.ISA.X86.NewEngine
