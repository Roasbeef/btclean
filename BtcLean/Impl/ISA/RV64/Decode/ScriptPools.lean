import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Decode.BlankArena
import BtcLean.Impl.ISA.RV64.Decode.Gave
import BtcLean.Impl.ISA.RV64.Decode.NewChunk

/-!
  # The pools of btcd on RV64

  The decoder takes its working memory from pools. There is one pool for each
  class of chunks, one for the script buffers and a channel for the small buffers
  of eight bytes. A pool of chunks is a channel in front of a `sync.Pool`.

  Each field is the theorem that a proof of the runtime function would give,
  together with the fact that btcd puts only such objects into the pool. The
  addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The type `*[]byte`. -/
abbrev chunkType : Word := 0x4a7060#64

/-- The type `*wire.scriptArena`. -/
abbrev arenaType : Word := 0x53f580#64

/-- The pool of the script buffers. -/
abbrev arenaPool : Word := 0xa77540#64

/-- The variable with the channel of the small buffers. -/
abbrev bufferChannel : Word := 0xa86ff8#64

/-- A send that does not wait. If X10 has a true result, the object has gone. -/
def Sent (G : Program) (s : State) (rs gs : List (Word × Nat)) (t : State) : Prop :=
  Returned G s rs G.fee (fun q _ => q 10 &&& 255#64 = 0#64) t ∨
    Gave G s rs gs G.fee (fun q _ => q 10 &&& 255#64 ≠ 0#64) t

/-- The pools. The structure for the class `i` lies at `pool i`. -/
structure ScriptPools (G : Program) (pool : Nat → Word) : Prop where
  /-- `selectnbsend` sends the chunk to which X11 points. X10 has the channel. -/
  send : ∀ (S : Given) (r : Nat → Word) (m : Memory) (c : Chunk) (i : Nat),
    Ready G S r m ((r 2 + 8#64, 16) :: c.ranges) [(r 11, 8)] G.deep G.fee →
    ChunkAt G m c i → (∀ s ∈ c.ranges, Off G s) → Within S.I (pool i, 8) →
    r 10 = readLE S.start (pool i) 8 → Shown G.p.readable 8 (r 11, 8) →
    readLE m (r 11) 8 = c.box →
    Leads G.p G.lib ⟨0x234e0#64, r, m⟩
      (Sent G ⟨0x234e0#64, r, m⟩ [(r 2 + 8#64, 16)] c.ranges)
  /-- `Pool.Put` takes the chunk at X12. -/
  put : ∀ (S : Given) (r : Nat → Word) (m : Memory) (c : Chunk) (i : Nat),
    Ready G S r m ((r 2 + 8#64, 24) :: c.ranges) [] G.deep G.fee →
    ChunkAt G m c i → (∀ s ∈ c.ranges, Off G s) → r 10 = pool i + 8#64 → r 11 = chunkType →
    r 12 = c.box →
    Leads G.p G.lib ⟨0x8aa50#64, r, m⟩
      (Gave G ⟨0x8aa50#64, r, m⟩ [(r 2 + 8#64, 24)] c.ranges G.fee fun _ _ => True)
  /-- `selectnbrecv` may receive a chunk. It stores its address at X10. -/
  receive : ∀ (S : Given) (r : Nat → Word) (m : Memory) (i : Nat), i < 4 →
    Ready G S r m [(r 2 + 8#64, 16), (r 10, 8)] [] G.deep 0 → Within S.I (pool i, 8) →
    r 11 = readLE S.start (pool i) 8 → Owned G.p.readable G.p.writable 8 (r 10, 8) →
    Leads G.p G.lib ⟨0x23518#64, r, m⟩
      (Returned G ⟨0x23518#64, r, m⟩ [(r 2 + 8#64, 16), (r 10, 8)] 0 fun q heap =>
        q 10 &&& 255#64 ≠ 0#64 →
          ∃ c, NewChunk G m heap c i ∧ readLE heap (r 10) 8 = c.box)
  /-- `Pool.Get` returns a chunk. -/
  get : ∀ (S : Given) (r : Nat → Word) (m : Memory) (i : Nat), i < 4 →
    Ready G S r m [(r 2 + 8#64, 8)] [] G.deep (G.fee + 2 * chunkSize i) →
    r 10 = pool i + 8#64 →
    Leads G.p G.lib ⟨0x8aae0#64, r, m⟩
      (Returned G ⟨0x8aae0#64, r, m⟩ [(r 2 + 8#64, 8)] (G.fee + 2 * chunkSize i) fun q heap =>
        q 10 = chunkType ∧ ∃ c, NewChunk G m heap c i ∧ q 11 = c.box)
  /-- `Pool.Get` returns a script buffer without chunks. -/
  getArena : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 8)] [] G.deep G.fee → r 10 = arenaPool →
    Leads G.p G.lib ⟨0x8aae0#64, r, m⟩
      (Returned G ⟨0x8aae0#64, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q heap =>
        q 10 = arenaType ∧ ∃ d cap, BlankArena G heap (q 11) d cap ∧
          Fresh G m heap [] (q 11, 72) ∧ Fresh G m heap [] (d, 8 * cap) ∧
            Apart (q 11, 72) (d, 8 * cap))
  /-- `Pool.Put` takes a script buffer without chunks. -/
  putArena : ∀ (S : Given) (r : Nat → Word) (m : Memory) (a d : Word) (cap : Nat),
    Ready G S r m [(r 2 + 8#64, 24), (a, 72), (d, 8 * cap)] [] G.deep G.fee →
    BlankArena G m a d cap → Off G (a, 72) → Off G (d, 8 * cap) → r 10 = arenaPool →
    r 11 = arenaType → r 12 = a →
    Leads G.p G.lib ⟨0x8aa50#64, r, m⟩
      (Gave G ⟨0x8aa50#64, r, m⟩ [(r 2 + 8#64, 24)] [(a, 72), (d, 8 * cap)] G.fee
        fun _ _ => True)
  /-- `selectnbrecv` may receive a small buffer. It stores the slice at X10. -/
  receiveBuffer : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 16), (r 10, 24)] [] G.deep 0 → Within S.I (bufferChannel, 8) →
    r 11 = readLE S.start bufferChannel 8 → Owned G.p.readable G.p.writable 8 (r 10, 24) →
    Leads G.p G.lib ⟨0x23518#64, r, m⟩
      (Returned G ⟨0x23518#64, r, m⟩ [(r 2 + 8#64, 16), (r 10, 24)] 0 fun q heap =>
        q 10 &&& 255#64 ≠ 0#64 →
          ∃ d, readLE heap (r 10) 8 = d ∧ readLE heap (r 10 + 16#64) 8 = 8#64 ∧
            Fresh G m heap [] (d, 8) ∧ Owned G.p.readable G.p.writable 1 (d, 8))
  /-- `selectnbsend` sends the small buffer whose slice is at X11. -/
  sendBuffer : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d : Word),
    Ready G S r m [(r 2 + 8#64, 16), (d, 8)] [(r 11, 24)] G.deep G.fee →
    Within S.I (bufferChannel, 8) → r 10 = readLE S.start bufferChannel 8 →
    Shown G.p.readable 8 (r 11, 24) → readLE m (r 11) 8 = d → readLE m (r 11 + 16#64) 8 = 8#64 →
    Owned G.p.readable G.p.writable 1 (d, 8) → Off G (d, 8) →
    Leads G.p G.lib ⟨0x234e0#64, r, m⟩
      (Sent G ⟨0x234e0#64, r, m⟩ [(r 2 + 8#64, 16)] [(d, 8)])

end BtcLean.Impl.ISA.RV64.Decode
