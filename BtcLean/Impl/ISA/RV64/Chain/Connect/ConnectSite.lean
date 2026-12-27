import BtcLean.Consensus.ChainState
import BtcLean.Impl.ISA.RV64.Chain.Connect.BestView
import BtcLean.Impl.ISA.RV64.Chain.Connect.BlockReady
import BtcLean.Impl.ISA.RV64.Chain.Connect.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
import BtcLean.Impl.ISA.RV64.Chain.Connect.RulesAt
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches
import BtcLean.Impl.ISA.RV64.Chain.RepeatBlock

/-!
# A call of `ConnectBlock`

The arguments are the chain state object, the block, the state for the verdict, the entry of the
block in the index, the coin view, and the option to check the block only.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The objects of the caller that the function changes, apart from the view and the caches: the
counters of the manager at `n`, the state, the flags of the block, and the place of the undo data
with the status in the entry of the index. -/
abbrev connectOutside (r : Nat → Word) (n : Word) : List (Word × Nat) :=
  [(n + 1696#64, 64), (r 12, 72), (r 11 + 104#64, 3), (r 13 + 84#64, 8)]

/-- A call for the block `b` on top of the chain state `s`. The manager is at `n` and the
parameters of the network are at `c`. -/
structure ConnectSite {V : CoinView p H} (B : BestView V) (K : ScriptCaches p H) (r : Nat → Word)
    (pow : Consensus.PowParams) (s : ChainState) (b : BtcLean.Block) (e : Word × BlockHeader)
    (rest : Branch) (n c : Word) (t : FlagTree) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (connectStack r)
  /-- The pointer to the manager. -/
  manager : Given p 8 (r 10 + 80#64, 8)
  /-- Its value. -/
  pointer : readLE m (r 10 + 80#64) 8 = n
  /-- The pointer to the manager of the block files. -/
  files : Given p 8 (r 10 + 72#64, 8)
  /-- The manager. -/
  node : ManagerAt p n c m
  /-- The counters of the manager. -/
  counters : Owned p.readable p.writable 8 (n + 1696#64, 64)
  /-- The pointer to the object for notifications. A fatal error asks for it. -/
  notifications : Shown p.readable 8 (n + 2000#64, 8)
  /-- The parameters of the network. -/
  rules : RulesAt p c t m
  /-- The block, the state, and what `CheckBlock` reads. -/
  ready : BlockReady p H pow b (r 11) (r 12) c m
  /-- The entry of the block in the index and the entries before it. -/
  branch : BranchAt p (e :: rest) m
  /-- The argument is the entry of the block. -/
  tip : r 13 = e.1
  /-- The program may change the place of the undo data and the status in the entry. -/
  status : Owned p.readable p.writable 4 (r 13 + 84#64, 8)
  /-- It has the header of the block. -/
  header : e.2 = b.header
  /-- The entries before it are the chain. -/
  chain : rest.headers = s.headers
  /-- The block is not the genesis block. -/
  some : rest ≠ []
  /-- It does not have the hash of the genesis block. -/
  other : b.header.hash ≠ ChainParams.mainnet.genesis.header.hash
  /-- The heights have 31 bits. -/
  low : rest.length + 2 ^ 16 ≤ 2 ^ 31
  /-- The option to check the block only. -/
  option : r 15 = 0#64 ∨ r 15 = 1#64
  /-- The hashes of the two blocks with old coinbases. -/
  repeats : RepeatHashes p m
  /-- The view has the coins of the chain. -/
  view : V.holds (r 14) s.utxos F m
  /-- It belongs to the last block of the chain. -/
  best : ∀ x ∈ s.headers.head?, B.best (r 14) x.hash F m
  /-- The caches for scripts. -/
  caches : K.holds m
  /-- The memory that the function changes is in use. -/
  taken : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned m q.1 q.2
  /-- It is apart from the view. -/
  off : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), ∀ f ∈ F, Apart f q
  /-- The caches are not on the stack. -/
  cached : ∀ q ∈ K.ranges, Apart q (connectStack r)
  /-- The other objects are not on the stack and not in the caches. -/
  gaps : ∀ q ∈ connectOutside r n, Apart q (connectStack r) ∧ ∀ k ∈ K.ranges, Apart q k
  /-- The counters are not in the state and not in the block. -/
  apart : Apart (n + 1696#64, 64) (r 12, 72) ∧ Apart (n + 1696#64, 64) (r 11 + 104#64, 3)
  /-- The counters are not in the entry. -/
  counted : Apart (n + 1696#64, 64) (r 13 + 84#64, 8)
  /-- The place in the entry is not in the state and not in the block. -/
  mark : Apart (r 13 + 84#64, 8) (r 12, 72) ∧ Apart (r 13 + 84#64, 8) (r 11 + 104#64, 3)

end BtcLean.Impl.ISA.RV64.Chain
