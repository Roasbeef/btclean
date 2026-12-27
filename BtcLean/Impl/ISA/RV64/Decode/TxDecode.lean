import BtcLean.Impl.ISA.RV64.Decode.TxBody
import BtcLean.Impl.ISA.RV64.Decode.TxFlag
import BtcLean.Impl.ISA.RV64.Decode.TxOpen
import BtcLean.Impl.ISA.RV64.Decode.TxVersion

/-!
  # The transaction reader of btcd

  Checked claims:

  * `ArenaMade.first`, `TxDone.first`: ranges that are new behind the entry are new for the caller.
  * `leads_txDecode`: btcd's `MsgTx.btcDecode` returns no error exactly if the Lean decoder reads a
    transaction with inputs. Then the structure in memory is this transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {m m' heap : Memory}
  {old N : List (Word × Nat)} {a buf arena : Word} {cost cost' spare : Nat}
  {s t : Arena} {bs rest : List UInt8} {tx : Tx}

/-- The first ranges to write do not meet each other. -/
private theorem separate_front {ws hs l : List (Word × Nat)} (h : Separate (ws ++ hs) l) :
    Separate ws [] := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨fun q mem => h.1 q ?_, ih h.2⟩
    rw [List.append_nil] at mem
    exact List.mem_append_left _ (List.mem_append_left _ mem)

/-- Ranges that are new behind the entry are new for the caller. -/
theorem ArenaMade.first (h : ArenaMade G m' heap a old N t)
    (live : ∀ x, G.heap.live m x → ISA.Outside old x → G.heap.live m' x) :
    ArenaMade G m heap a old N t :=
  { h with
    fresh := fun q mem x hit => by
      obtain ⟨one, two, three, four⟩ := h.fresh q mem x hit
      refine ⟨one, two, three, fun was => ?_⟩
      by_cases out : ISA.Outside old x
      · exact four (live x was out)
      · rw [outside_iff] at out
        push Not at out
        exact out }

/-- The same for the result of the function. -/
theorem TxDone.first (h : TxDone G S m' heap a buf arena old N cost' spare tx rest t)
    (live : ∀ x, G.heap.live m x → ISA.Outside old x → G.heap.live m' x)
    (room : G.heap.room m + cost' ≤ G.heap.room m' + cost) :
    TxDone G S m heap a buf arena old N cost spare tx rest t where
  made := h.made
  ranges := h.ranges.first live
  buffer := h.buffer
  room := by have := h.room; omega

/-- The result of the transaction reader for the bytes `bs`. The script buffer was `s`. -/
inductive TxResult (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (s : Arena)
    (cost spare : Nat) (bs : List UInt8) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The function returns no error and the transaction. -/
  | read (fine : q 10 = 0#64) (tx : Tx) (rest : List UInt8) (t : Arena) (N : List (Word × Nat))
    (found : Codec.decode bs = some (tx, rest)) (some : slots tx ≠ [])
    (done : TxDone G S m heap (r 10) (r 12) (r 8) (arenaRanges s) N cost spare tx rest t)
  /-- The function returns an error. The bytes do not encode a transaction with inputs. -/
  | refused (bad : q 10 ≠ 0#64) (t : Arena) (N : List (Word × Nat))
    (none : ∀ tx rest, Codec.decode bs = some (tx, rest) → slots tx = [])
    (made : ArenaMade G m heap (r 8) (arenaRanges s) N t)

/-- btcd's `MsgTx.btcDecode` returns no error exactly if the Lean decoder reads a transaction with
inputs. Then the structure in memory is this transaction. -/
theorem leads_txDecode (lib : ReaderLibrary G S pool) (args : TxArgs G r)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m (txRanges r ++ [(s.array, 8 * s.room)]) (chunkRanges s.chunks)
      (txDepth G + 480) cost)
    (able : ∀ t ∈ chunkRanges s.chunks, Able G S t)
    (pairs : (chunkRanges s.chunks).Pairwise Apart) (arena : ArenaAt G m (r 8) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i)
    (far : ∀ t ∈ chunkRanges s.chunks, Off G t) (buffer : BufferAt G S m (r 12) bs)
    (short : bs.length ≤ 4000000) (reserve : 8 * G.fee ≤ spare)
    (budget : climb G s.size + 8 * (bs.length * G.fee) + 64 * bs.length + spare + 6 * G.fee ≤
      cost) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase, r, m⟩
      (Gave G ⟨btcdRV64TxDecodeBase, r, m⟩ (txRanges r) (arenaRanges s) cost
        (TxResult G S r m s cost spare bs)) := by
  refine leads_txOpen lib args jumps code ready able pairs arena chunks far buffer short budget ?_
  intro m₁ t ws cost' k f u heap ⟨live, room, writes, st, empty, u2, u27, u11, u12, u15, u17⟩
  have site : TxSite G S pool r m ws (arenaRanges s) :=
    ⟨lib, args, ready.less (fun q mem => ⟨q, List.mem_append_left _ mem, fun _ => id⟩)
      (fun _ mem => nomatch mem) (separate_front ready.separate) le_rfl (Nat.zero_le _), writes⟩
  have refuse : (∀ tx rest, Codec.decode bs = some (tx, rest) → slots tx = []) →
      ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₁ heap (r 8) (arenaRanges s) N t →
      TxResult G S r m s cost spare bs q heap := fun none q heap t N bad made =>
    .refused bad t N none (made.first live)
  refine leads_txVersion site st u2 u27 u11 u12 u15 u17 (fun no =>
    refuse fun tx rest found => ?_) ?_
  · by_contra full
    obtain ⟨v, t, n, r, _, _, _, _, _, _, _, one, two, -⟩ := parts_of_tx found full
    rw [no v t one] at two
    cases two
  intro v tail n left heap k u one two st version u2 u27 u10
  refine leads_txFlag site st reserve u2 u27 u10 (fun zero no => refuse fun tx rest found => ?_) ?_
  · by_contra full
    obtain ⟨v, t, n, r, _, _, _, _, _, _, _, one', two', three, -⟩ := parts_of_tx found full
    rw [one] at one'
    cases one'
    rw [two] at two'
    cases two'
    rcases three with ⟨some, -⟩ | ⟨-, -, t', eq, count⟩
    · exact some zero
    · rw [no t' eq] at count
      cases count
  intro f b c rest heap k u three st shown value msg u2 u27 u5
  refine leads_txBody (v := v) site st empty reserve u5 shown value
    ((msg.read (by region)).trans version) u2 u27 (fun no =>
    refuse fun tx rest found => ?_) ?_
  · by_contra full
    obtain ⟨v, t, n, r, _, _, _, _, _, _, _, one', two', three', four⟩ := parts_of_tx found full
    rw [one] at one'
    cases one'
    rw [two] at two'
    cases two'
    obtain ⟨rfl, rfl, rfl⟩ := three.same three'
    exact no _ _ _ _ _ four
  intro ins outs wits lock rest four q heap t N fine done
  obtain ⟨tx, found, some, inputs, witnesses, outputs, versions, locks⟩ :=
    tx_of_parts one two three four
  exact .read fine tx rest t N found some
    ((done tx inputs witnesses outputs versions locks).first live room)

end BtcLean.Impl.ISA.RV64.Decode
