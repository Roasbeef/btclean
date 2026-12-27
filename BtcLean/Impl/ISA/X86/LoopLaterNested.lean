import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.X86.LoopLaterRun
import BtcLean.Impl.ISA.X86.LoopNestedEnding
import BtcLean.Impl.ISA.X86.LoopProgramSupply
import BtcLean.Impl.ISA.X86.LoopRedeemSupply
import BtcLean.Impl.ISA.X86.LoopSpendHash

/-!
  # Execute agrees with Script on witness programs of later versions inside P2SH on x86-64

  The output script is a P2SH script. The input script pushes the redeem script, which is a
  witness program with a version from 1 to 16. Inside P2SH there is no Taproot, so such a
  program starts no script. The consensus rule rejects each other input script for such a
  redeem script.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

set_option maxRecDepth 65536

variable {j : Job} {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {ctx : SpendContext} {pl : Place} {S : Scripts} {base F need n i count room c d e k fee : Nat}
  {h pays turn pay copy fees : Nat} {w : Turn} {link prog wit : Word} {s : State}
  {program redeem : List UInt8}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The redeem script leaves the program, and the program decides. -/
theorem later_ends (N : RedeemNeeds j lib d e k fee c S)
    (Q : ∀ table text cap script,
      ExitNeeds (j.relist table 3 2 text cap script) lib d fees h pays turn pay copy)
    (found : witnessProgram? redeem = some (n, program))
    (U : Unstarted j.ctx.flags n program true) :
    Ending j lib S [] (laterBudget j.H)
      (fun _ => LaterInput j.p j.pl.vm i prog program n wit count room)
      (fun stack => stack = [redeem])
      (fun x _ => x = redeem ∧ castToBool program = true) where
  steady fits _ _ _ _ _ facts same last := facts.steady fits same fun x hit =>
    last x (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
  quiet _ _ _ _ := .inr ⟨scriptHash_bare N.lock, fun stack eq x mem => by
    rw [eq] at mem
    exact List.mem_singleton.mp mem ▸ later_bare found U.1⟩
  parses _ _ h := h.1 ▸ later_parses found U.1
  exits {w link new x rest m t} stack small valid top canonical facts more := by
    obtain ⟨same, none_⟩ := List.cons.inj stack
    obtain rfl := List.map_eq_nil_iff.mp none_
    obtain ⟨shape, few, _, high⟩ := later_shape found U.1
    have filled : x.bytes ≠ [] := by
      rw [same, shape]
      exact List.cons_ne_nil _ _
    have ready := more.ready
    obtain ⟨cost, spent⟩ := more.spent
    rcases more.place with ⟨none, _⟩ | ⟨_, round, spares⟩
    · exact absurd none filled
    have fields := (ready.turn_kept spent).2
    have kept : LaterInput j.p j.pl.vm i prog program n wit count room
        (fun y => w.I y ∨ Hits (new, 72) y) t.mem :=
      facts.steady ready.holds.engine.read.1 (fun y mem =>
        ⟨.inl mem, (ready.stretch (turn_spent spent)).1 y mem⟩) fun y hit =>
          fields y (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
    have T := N.turn.toEndNeeds
    have R := Q new x.ptr x.cap x.bytes
    exact (later_runs (j := j.relist new 3 2 x.ptr x.cap x.bytes) (nested := true)
      (w := w.start (Hits (new, 72)) [] 0 (laterBudget j.H))
      (N.redeem new x.ptr x.cap x.bytes more.lined small valid)
      ⟨⟨T.code, T.loop, T.clear, T.error, T.deep⟩, T.version, T.base, T.rows⟩ R.check R.tools
      ⟨R.deep.1, by have := R.deep.2.1; omega⟩ kept U ⟨few, high⟩ (by
        change (Interpreter.run { j.ctx with script := x.bytes } (x.bytes.drop 0) _).map _ = _
        rw [same]
        exact later_leaves found U.1) round (List.length_pos_iff.mpr filled) top
      (.inr ⟨rfl, rfl, rfl⟩) N.mark canonical le_rfl).mono
      fun u L => Over.redeemed (j := j.script S 1) (ex := []) (stack := []) ⟨L.run, L.verdict.trans
        ⟨fun yes => ⟨same, yes⟩, fun yes => yes.2⟩, L.spent.imp fun _ spent =>
          spent.wider (fun _ mem => List.mem_append_right _ mem) le_rfl⟩ more.free spent

/-- The heap for the redeem script and for the steps around it. -/
def laterNestedBudget (H : GoHeap) (F c : Nat) : Nat :=
  543 * F + laterBudget H + H.charge 96 + 4 * H.charge 24 + c

/-- btcd's Execute agrees with the Script rule on every spend of a witness program of a later
version inside P2SH. The witness is arbitrary. The engine holds the signature cache `sc`, and
CheckSignature meets its contract for the caches that `C` allows. -/
theorem execute_later_nested_spend (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ctx pl S base need f 1 False sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (push : (S 0).1 = pushEncoding redeem)
    (lock : isPayToScriptHash (S 1).1 = true) (found : witnessProgram? redeem = some (n, program))
    (later : n ≠ 0) (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterNestedBudget H F c ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (full : readLE s.mem (pl.vm + 144) 8 = 2)
    (h : Called ((programJob p H flags ctx pl S F (need + 248) 1 False sc C).script S 0) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap))
    (witness : List (List UInt8)) :
    Served p lib (Returned (programJob p H flags ctx pl S F (need + 248) 1 False sc C) w link
      (verifyScript flags ctx (S 0).1 (S 1).1 witness = .ok ()) s) s := by
  have U : Unstarted flags n program true := ⟨later, fun _ _ => nofun⟩
  have facts : ProgramInputs p ctx pl S w.I s.mem 1 False sc C :=
    ProgramInputs.whole h.ready.extra
  have user := facts.image.user
  have lined : pl.table.toNat % 8 = 0 := (facts.inputs.entry 0 (by omega)).lined
  have short : redeem.length ≤ 42 := (Spend.witnessProgram_shape found).1
  have small : redeem.length ≤ 520 := by omega
  have size : (S 0).1.length ≤ 10000 := by
    have := pushEncoding_length_le small
    rw [push]
    omega
  have start : nextIndex S 0 2 = 0 := ite_eq_right fun yes => by
    obtain ⟨op, tail, eq, _⟩ := read_pushEncoding small
    rw [push, eq] at yes
    exact absurd yes.2 (List.cons_ne_nil _ _)
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [push]
      exact Spend.parses_of_isPushOnly (push_only small)
    · exact Spend.parses_of_scriptHash lock
  have N := redeem_needsBy
    (extra := (programJob p H flags ctx pl S F (need + 248) 1 False sc C).extra)
    (steady := (programJob p H flags ctx pl S F (need + 248) 1 False sc C).steady)
    (fun _ _ h => ⟨h.whole.inputs, h.whole.image⟩) r calls.scripts user two tap rows lined
    (fun pl' script => P .base pl' script nofun) more copy parsed size lock checks
  have E := later_ends (i := i) (room := room) (prog := prog) (wit := wit) (count := count) N
    (fun _ _ _ _ => exit_needs (sc := sc) (C := C) r calls P more copy rfl (.inr ⟨rfl, rfl, rfl⟩))
    found U
  rw [← start] at h
  refine (execute_redeemed (j := programJob p H flags ctx pl S F (need + 248) 1 False sc C) N E
    .none
    (fun _ _ h => h.whole.inputs.image.text (by simp [loopTexts])) fresh top ?_ h A
    (fun stack eq => ?_) full).mono
    fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  · exact rich
  · rw [push, evalList_push small] at eq
    exact (Except.ok.inj eq).symm
  · rw [push, evalList_push small, later_nested_rule found U lock p2sh active []]
    change Accepted _ ∧ redeem = redeem ∧ _ ↔ _
    simp [programJob]

/-- btcd's Execute agrees with the consensus rule on the input `k` of the transaction, which
spends the coin `coin`. The witness is arbitrary. The engine holds the signature cache `sc`, and
CheckSignature meets its contract for the caches that `C` allows. -/
theorem execute_later_nested_acceptsBy {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn}
    {coin : Coin} (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f 1 False sc C)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (push : (S 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (S 1).1 = true)
    (found : witnessProgram? redeem = some (n, program)) (later : n ≠ 0)
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterNestedBudget H F c ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (full : readLE s.mem (pl.vm + 144) 8 = 2)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 False sc C).script S 0) w link s)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H f.stack f.check K heap →
      SigCache.Checks p lib H (120 + f.stack) f.check K heap (C K heap)) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 False sc C) w link (scriptCheck flags coins k tx = true) s) s := by
  rw [propext (scriptCheck_iff ordered selected spent left right)]
  exact execute_later_nested_spend r calls two tap rows P more copy push lock found later p2sh
    active fresh top rich A full h checks (tx.inputWitness k)

/-- btcd's Execute agrees with the consensus rule on the input `k` of the transaction, which
spends the coin `coin`. The witness is arbitrary. -/
theorem execute_later_nested_accepts {coins : List Coin} {tx : Tx} {k : Nat} {input : TxIn}
    {coin : Coin} (r : Runtime p lib H f) (calls : ProgramCalls p lib H f.stack)
    (two : pl.count = 2) (tap : pl.tap = 0) (rows : pl.rows = 1003)
    (P : ProgramPrices p H flags ⟨coins.map Coin.output, k, tx⟩ pl S base need f 1 False)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[k]? = some input) (spent : coins[k]? = some coin)
    (left : (S 0).1 = input.scriptSig.code.val)
    (right : (S 1).1 = coin.output.scriptPubKey.code.val)
    (push : (S 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (S 1).1 = true)
    (found : witnessProgram? redeem = some (n, program)) (later : n ≠ 0)
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : laterNestedBudget H F c ≤ w.spare)
    (A : LaterInput p pl.vm i prog program n wit count room w.I s.mem)
    (full : readLE s.mem (pl.vm + 144) 8 = 2)
    (h : Called ((programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 False).script S 0) w link s) :
    Served p lib (Returned (programJob p H flags ⟨coins.map Coin.output, k, tx⟩ pl S F
      (need + 248) 1 False) w link (scriptCheck flags coins k tx = true) s) s :=
  execute_later_nested_acceptsBy r calls two tap rows P more copy ordered selected spent left right
    push lock found later p2sh active fresh top rich A full h
    fun K heap _ => (r.signing K heap).checks

end BtcLean.Impl.ISA.X86.Loop
