import BtcLean.Impl.ISA.BlockRules.JoinRules
import BtcLean.Impl.ISA.RV64.Chain.BtcdContextVersion
import BtcLean.Impl.ISA.RV64.Chain.Go.LastCheckpointAt
import BtcLean.Impl.ISA.RV64.Chain.Go.RulesAt
import BtcLean.Impl.ISA.RV64.Chain.RuleState

/-!
  # The rules that depend on the height in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinRules`: the function finds out whether the block is above the last checkpoint, and
    whether the rules of BIP66 and BIP65 count for its height and its version.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m₁ : Memory}
  {ws hs₀ hs ks new : List (Word × Nat)} {cost depth n k : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {l : List BlockHeader} {P : ChainParams} {b : BtcLean.Block}
  {claim : (Nat → Word) → Memory → Prop} {q : Nat → Word} {heap : Memory} {last : Option Nat}
  {p2sh segwit : Prop} [Decidable p2sh] [Decidable segwit]

/-- The place of the last of several elements with 16 bytes. -/
theorem last_index {n : Nat} :
    (BitVec.ofNat 64 (n + 1) + 18446744073709551615#64) <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function compares the height with that of the last checkpoint. -/
theorem leads_joinPoint {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image heap)
    (still : Still S.I S.start heap) (point : LastCheckpointAt G S (u 10) last) {height : Nat}
    (low : height < 2 ^ 31) (at10 : q 10 = u 10) (at15 : q 15 = BitVec.ofNat 64 height)
    (next : ∀ v, v 7 = (if AboveCheckpoint last height then 1#64 else 0#64) →
      Keeps [1, 2, 6, 10, 14, 15, 27] v q → Leads G.p G.lib ⟨0x2fc4f4#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6930#64, q, heap⟩ post := by
  have shown₂ := point.shown
  have own₂ := point.own
  obtain ⟨rfl, len⟩ | ⟨top₁, len, rfl, small, few, at_, some, shown₃, own₃, value⟩ := point.value
  · go_run
    rw [ite_eq_left len]
    go_run 0x424
    exact next _ (by simp only [↓readPut]; exact (ite_eq_left nofun).symm) (by rv_keeps)
  · change readLE S.start (u 10 + 8#64) 8 = _ at at_
    go_run
    rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    go_run
    rw [last_index, BitVec.add_comm (BitVec.ofNat 64 (16 * len)), ite_eq_right some]
    have less : AboveCheckpoint (.some top₁) height ↔ top₁ < height :=
      ⟨fun h => h _ rfl, fun h n mem => Option.some.inj mem ▸ h⟩
    go_run
    rw [signed_height small, toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · go_run 0x424
      exact next _ (by simp only [↓readPut]; exact (ite_eq_left (less.mpr (by omega))).symm)
        (by rv_keeps)
    · go_run 0x424
      exact next _ (by simp only [↓readPut]; exact (ite_eq_right (mt less.mp (by omega))).symm)
        (by rv_keeps)

/-- The program compares two heights, then it negates the flag. -/
theorem rule_flag {version : Int} {h : BlockHeader} {height first : Nat}
    (enough : version ≤ h.signedVersion) :
    (if (if (height : Int) < first then 1#64 else 0#64 : Word).toNat < 1 then 1#64 else 0#64) =
      if RuleCounts version first h height then 1#64 else 0#64 := by
  by_cases lt : height < first
  · have one : (if (height : Int) < first then 1#64 else 0#64 : Word) = 1#64 :=
      ite_eq_left (by exact_mod_cast lt)
    rw [one, ite_eq_right (by decide), ite_eq_right fun both => absurd both.2 (by omega)]
  · have one : (if (height : Int) < first then 1#64 else 0#64 : Word) = 0#64 :=
      ite_eq_right (by exact_mod_cast lt)
    rw [one, ite_eq_left (by decide), ite_eq_left ⟨enough, by omega⟩]

set_option maxRecDepth 65536 in
/-- The flag for BIP66. -/
theorem leads_joinBip66 {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image heap)
    (still : Still S.I S.start heap) (rules : RulesAt G S (q 6) P) {h : BlockHeader}
    {height : Nat} (low : height < 2 ^ 31) (version : (q 9).toInt = h.signedVersion)
    (at15 : q 15 = BitVec.ofNat 64 height)
    (next : ∀ v, v 16 = (if RuleCounts 3 P.scriptFlags.derSigHeight h height then 1#64 else 0#64) →
      Keeps [1, 2, 6, 7, 9, 10, 14, 15, 27] v q → Leads G.p G.lib ⟨0x2fc514#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc4fa#64, q, heap⟩ post := by
  have shown := rules.shown
  have own := rules.own
  have first := rules.bip66
  have small := rules.low66
  go_run
  rw [version]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run 0x444
    exact next _ (by simp only [↓readPut]; exact (ite_eq_right (by omega)).symm) (by rv_keeps)
  · go_run 0x444
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut]
    rw [signed_height small, toInt_small (by omega), toInt_small (by omega)]
    exact rule_flag (by omega)

set_option maxRecDepth 65536 in
/-- The flag for BIP65. -/
theorem leads_joinBip65 {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image heap)
    (still : Still S.I S.start heap) (rules : RulesAt G S (q 6) P) {h : BlockHeader}
    {height : Nat} (low : height < 2 ^ 31) (version : (q 9).toInt = h.signedVersion)
    (at15 : q 15 = BitVec.ofNat 64 height)
    (next : ∀ v, v 6 = (if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h height then 1#64
        else 0#64) →
      Keeps [1, 2, 10, 14, 15, 27] v q → Leads G.p G.lib ⟨0x2fc536#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc51c#64, q, heap⟩ post := by
  have shown := rules.shown
  have own := rules.own
  have first := rules.bip65
  have small := rules.low65
  go_run
  rw [version]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run 0x466
    exact next _ (by simp only [↓readPut]; exact (ite_eq_right (by omega)).symm) (by rv_keeps)
  · go_run 0x466
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut]
    rw [signed_height small, toInt_small (by omega), toInt_small (by omega)]
    exact rule_flag (by omega)

set_option maxRecDepth 65536 in
/-- The function stores three flags. -/
theorem leads_joinRules (lib : CoinRuntime G V)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (rules : RulesAt G S (S.data (u 10 + 48#64)) P) (point : LastCheckpointAt G S (u 10) last)
    (box : BlockBoxAt G S (u 12) b) (low : l.length < 2 ^ 31)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap) (setup : JoinSetup u d txs.length p2sh segwit heap)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread) (at10 : q 10 = u 10)
    (at6 : q 6 = S.data (u 10 + 48#64)) (at14 : q 14 = u 11)
    (at15 : q 15 = BitVec.ofNat 64 l.length)
    (done : ∀ q last', JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs
        hs₀ hs ks t n m₁ last' → JoinKept u p last' → JoinSetup u d txs.length p2sh segwit last' →
      JoinRules u (AboveCheckpoint last l.length)
        (RuleCounts 3 P.scriptFlags.derSigHeight b.header l.length)
        (RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight b.header l.length) last' →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread → q 10 = u 10 → q 14 = u 11 →
      Leads G.p G.lib ⟨0x2fc53a#64, q, last'⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f6930#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain, node, block, view_, none_, best, hash, map⟩ := kept
  obtain ⟨data, size, hashes, witness, state_⟩ := setup
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have shown₁ := rules.shown
  have own₁ := rules.own
  have bip65 := rules.bip65
  have bip66 := rules.bip66
  have low65 := rules.low65
  have low66 := rules.low66
  refine leads_joinPoint connect still point low at10 at15 fun v above keeps => ?_
  have top' : v 2 = _ := (keeps 2 (by simp)).trans top
  have thread' : v 27 = _ := (keeps 27 (by simp)).trans thread
  have at10' : v 10 = _ := (keeps 10 (by simp)).trans at10
  have at6' : v 6 = _ := (keeps 6 (by simp)).trans at6
  have at14' : v 14 = _ := (keeps 14 (by simp)).trans at14
  have at15' : v 15 = _ := (keeps 15 (by simp)).trans at15
  clear keeps top thread at10 at6 at14 at15
  have msg := box.msg.header
  have version := msg.version
  have shown₂ := box.shown
  have own₂ := box.own
  have shown₃ := msg.shown
  have own₃ := msg.own
  have signed := version_signed b.header
  have shown₁ := rules.shown
  have own₁ := rules.own
  have bip65 := rules.bip65
  have bip66 := rules.bip66
  have low65 := rules.low65
  have low66 := rules.low66
  go_run 0x42a
  refine leads_joinBip66 (P := P) (h := b.header) connect still ?_ low ?_ ?_ fun v₂ der keeps => ?_
  · simpa only [↓readPut] using rules
  · simp only [↓readPut]
    exact signed
  · simp only [↓readPut]
  have top : v₂ 2 = u 2 + 18446744073709551368#64 :=
    (keeps 2 (by simp)).trans (by simp only [↓readPut])
  have thread : v₂ 27 = G.thread :=
    (keeps 27 (by simp)).trans (by simp only [↓readPut])
  have at10 : v₂ 10 = u 10 :=
    (keeps 10 (by simp)).trans (by simp only [↓readPut])
  have at6 : v₂ 6 = S.data (u 10 + 48#64) :=
    (keeps 6 (by simp)).trans (by simp only [↓readPut])
  have at7 : v₂ 7 = if AboveCheckpoint last l.length then 1#64 else 0#64 :=
    (keeps 7 (by simp)).trans (by simp only [↓readPut])
  have at9 : v₂ 9 = BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 b.header.version.toNat)) :=
    (keeps 9 (by simp)).trans (by simp only [↓readPut])
  have at14 : v₂ 14 = u 11 :=
    (keeps 14 (by simp)).trans (by simp only [↓readPut])
  have at15 : v₂ 15 = BitVec.ofNat 64 l.length :=
    (keeps 15 (by simp)).trans (by simp only [↓readPut])
  clear keeps top' thread' at10' at6' at14' at15'
  go_run 0x44c
  refine leads_joinBip65 (S := S) (P := P) (h := b.header) connect ?_ ?_ low ?_ ?_
    fun v₃ locks keeps => ?_
  · exact (now.stores (by region)).world.still
  · rw [at6]
    exact rules
  · rw [at9]
    exact signed
  · exact at15
  have top' : v₃ 2 = u 2 + 18446744073709551368#64 := (keeps 2 (by simp)).trans top
  have thread' : v₃ 27 = G.thread := (keeps 27 (by simp)).trans thread
  have at10' : v₃ 10 = u 10 := (keeps 10 (by simp)).trans at10
  have at14' : v₃ 14 = u 11 := (keeps 14 (by simp)).trans at14
  clear keeps top thread at10 at6 at7 at9 at14 at15
  go_run 0x46a
  refine leads_name (fun mid => Changes (joinWrites (u 2) (u 13)) heap mid ∧ SequenceCode G.p mid ∧
    JoinKept u p mid ∧ JoinSetup u d txs.length p2sh segwit mid ∧ JoinRules u
      (AboveCheckpoint last l.length) (RuleCounts 3 P.scriptFlags.derSigHeight b.header l.length)
      (RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight b.header l.length) mid)
    ⟨by delta joinWrites; region, ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
      connect⟩, header⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩⟩ fun last' ⟨stores, code', kept', setup', flags⟩ => ?_
  case refine_18 =>
    delta joinWrites at stores
    have ⟨now', pool'⟩ := now.commit pool (stores.mono (by simp))
    have others' := (now.commit others (stores.mono (by simp))).2
    exact done _ last' ⟨code', now', pool', others', far, coins.same lib.maps
      (pool.same (by region) stores),
      same_all same (others.same (by region) stores), fun s mem =>
        (fresh s mem).last (pool'.held s mem)⟩ kept' setup' flags top' thread' at10' at14'
  all_goals simp only [readMemory, state_]
  all_goals split <;> rfl

end BtcLean.Impl.ISA.RV64.Chain
