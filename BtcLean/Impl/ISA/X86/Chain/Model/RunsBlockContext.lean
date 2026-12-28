import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockContext
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContext
import BtcLean.Impl.ISA.X86.Chain.Model.RunsCheckWitness

/-!
  # The assumptions about btcd's checkBlockContext can hold on x86-64

  The memory has a chain, a network without checkpoints and a block with its btcutil.Tx
  structures. Every deployment is active in this program.

  Checked claims:
  * `runs_blockContext`: checkBlockContext returns its verdict in a program that meets all
    assumptions at once, for each chain, each network and each block of moderate size that
    starts with a coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (ContextVerdict)
open BtcLean.Impl.ISA.RV64.Chain.Model (Usable behindChain boxedInput boxedInput_length chainPart
  chainPart_length linksAt msgAt rawsAt restAt restAt_even)
open BtcLean.Impl.ISA.RV64.Go (Given NetworkAt NewCaches boxCells flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Consensus
open Go Wide

/-- checkBlockContext returns in this program. So its theorem says something. -/
theorem runs_blockContext (P : HeaderChainParams) (usable : Usable P.pow)
    (small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip66Height < 2 ^ 31 ∧
      P.version.bip65Height < 2 ^ 31) (h' : BlockHeader) (l : List BlockHeader)
    (few : l.length < 4000) (fast : Bool) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact)
    {csv segwit : Nat} (one : csv ≤ l.length + 1) (two : segwit ≤ l.length + 1)
    (b : BtcLean.Block) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (count : b.txs.val.length ≤ 50) (size : b.size ≤ 0x100000)
    (fits : (boxedInput 0 b (chainPart (restAt 0 b) (h' :: l) P)).length ≤ 0x100000)
    (f : Flags) (fs : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List Word),
      NetworkAt G.base S (r 0) P.pow ∧ BlockBoxAt G S (r 3) b ∧
      CtxAt G S nodeTable (r 1) (h' :: l) ∧ r 7 = flagWord fast ∧
      Leads G.p G.lib ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
        (Returned G ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
          ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs) (contextCost G b.txs.val)
            fun q heap => BlockContextOutcome
              (ContextVerdict P fast false (.onTop (h' :: l) b.header) true (· = .none))
              (ContextRules fast b (l.length + 1)
                (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
                P.version.bip34Height segwit)
              (∃ new, NewCaches G.base m [] bs b.txs.val new heap) (q 0)) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  have few' : (h' :: l).length ≤ 4000 := by
    rw [List.length_cons]
    omega
  have cheap : contextCost simple b.txs.val ≤ 0x8000000 := by
    have := witnessCost_le count sum
    have fee : simple.fee = 0x10000 := rfl
    rw [contextCost, contextBodyCost, fee]
    omega
  generalize start : restAt 0 b = a at fits
  have even : a % 8 = 0 := start ▸ restAt_even 0 b
  have pos : 0 < a := by
    rw [← start, restAt, rawsAt, msgAt, linksAt]
    omega
  have length := chainPart_length (a := a) (P := P) few'
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed b 0 (by decide) (chainPart a (h' :: l) P)
    (by omega) fits (fun k => if k = 0 then BitVec.ofNat 64 (a + behindChain (h' :: l) P.pow) else
      if k = 3 then 0x0f001000#64 else if k = 1 then BitVec.ofNat 64 (a + 256 * l.length) else
        flagWord fast) (spill := 32) (depth := 832 + 216) (by decide) (by decide) cheap
  have r0 := args 0 (by decide)
  have r3 := args 3 (by decide)
  have r1 := args 1 (by decide)
  have r7 := args 7 (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at r0 r3 r1 r7
  have rest := call.rest
  rw [start] at rest
  obtain ⟨chain, o, at_, net, versions, shown, own, none, sig⟩ :=
    rest.chainPart even pos few usable small
  rw [← r0] at at_
  subst at_
  have low := call.low
  have near : Near S := fun x own => (low x own).trans (by decide)
  have chain : CtxAt simple S nodeTable (r 1) (h' :: l) :=
    ⟨r1 ▸ near_chain low chain.1, (ite_eq_right (by cases ·)).symm⟩
  have net := near_network (serve := fun pc => (table.lookup pc).getD id) low net
  have shown := near_shown near own shown
  have unsigned : Unsigned simple S (r 0) :=
    ⟨near_shown near sig.own sig.shown, sig.own, sig.nil⟩
  have box := call.box
  have links := call.links
  rw [← r3] at box links
  have eq : BitVec.ofNat 64 (restAt 0 b + (chainPart a (h' :: l) P).length) = r 0 + 240#64 := by
    rw [start, length, r0, ← Nat.add_assoc, BitVec.ofNat_add]
  have ready := call.behind 16 (by decide)
  have zero := call.zero
  have words := call.words (by rw [start, length, behindChain]; omega) 16 (by decide)
  rw [eq] at ready zero words
  have clear (x : Word) (sub : ∀ y, Hits (x, 8) y → Hits (r 0 + 240#64, 0x1000) y) :
      readLE S.start x 8 = 0#64 :=
    (read_agree (m := fun _ => 0) fun y hit => zero y (sub y hit)).trans (by simp [readLE])
  have checks : Checkpoints simple S (r 0) 0#64 0#64 (fun _ _ => true) (· = .none) :=
    checkpoints_none shown own none words
  have flags : r 7 &&& 1#64 = flagWord fast := by
    rw [r7]
    cases fast <;> rfl
  have result := leads_blockContext (f := f) (fs := fs) call.contextLibs call.contextCode
    call.logger (simple_deployment one) (simple_deployment two) ready call.args box links
    (by omega) call.caches txs base call.null chain flags net unsigned versions checks
    (clear _ fun x hit => ?_) (clear _ fun x hit => ?_) some bounds valid fixed
  · exact ⟨simple, S, r, S.start, bs, net, box, chain, r7, result⟩
  · have hit : (x - (r 0 + 240#64)).toNat < 8 := hit
    exact show (x - (r 0 + 240#64)).toNat < 0x1000 by omega
  · have hit : (x - (r 0 + 248#64)).toNat < 8 := hit
    change (x - (r 0 + 240#64)).toNat < 0x1000
    bv_omega

end BtcLean.Impl.ISA.X86.Chain.Model
