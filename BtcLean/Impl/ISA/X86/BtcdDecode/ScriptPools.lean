import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Decode.BlankArena
import BtcLean.Impl.ISA.RV64.Decode.NewChunk
import BtcLean.Impl.ISA.X86.BtcdDecode.Gave
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The pools of btcd on x86-64

  The decoder takes its working memory from pools. There is one pool for each
  class of chunks, one for the script buffers and a channel for the small buffers
  of eight bytes. A pool of chunks is a channel in front of a `sync.Pool`.
  Each field is the theorem that a proof of the runtime function would give,
  together with the fact that btcd puts only such objects into the pool. The
  addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Off)
open BtcLean.Impl.ISA.RV64.Decode (BlankArena Chunk ChunkAt NewChunk chunkSize)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The type `*[]byte`. -/
abbrev chunkType : Word := 0x9bdce0#64

/-- The type `*wire.scriptArena`. -/
abbrev arenaType : Word := 0xa55860#64

/-- The pool of the script buffers. -/
abbrev arenaPool : Word := 0xfa1540#64

/-- The variable with the channel of the small buffers. -/
abbrev bufferChannel : Word := 0xfb0eb8#64

/-- A send that does not wait. If AL has a true result, the object has gone. -/
def Sent (G : Program) (s : State) (rs gs : List (Word × Nat)) (t : State) : Prop :=
  Returned G s rs G.fee (fun q _ => q 0 &&& 255#64 = 0#64) t ∨
    Gave G s rs gs G.fee (fun q _ => q 0 &&& 255#64 ≠ 0#64) t

/-- The pools. The structure for the class `i` lies at `pool i`. -/
structure ScriptPools (G : Program) (pool : Nat → Word) : Prop where
  /-- `selectnbsend` sends the chunk to which RBX points. RAX has the channel. -/
  send : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (c : Chunk)
    (i : Nat),
    Ready G S r m ((r 4 + 8#64, 16) :: c.ranges) [(r 3, 8)] G.deep G.fee →
    ChunkAt G.base m c i → (∀ s ∈ c.ranges, Off G.base s) → Within S.I (pool i, 8) →
    r 0 = readLE S.start (pool i) 8 → Shown (reads G.p) 8 (r 3, 8) →
    readLE m (r 3) 8 = c.box →
    Leads G.p G.lib ⟨0x4190e0#64, r, f, m, fs⟩
      (Sent G ⟨0x4190e0#64, r, f, m, fs⟩ [(r 4 + 8#64, 16)] c.ranges)
  /-- `Pool.Put` takes the chunk at RCX. -/
  put : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (c : Chunk) (i : Nat),
    Ready G S r m ((r 4 + 8#64, 24) :: c.ranges) [] G.deep G.fee →
    ChunkAt G.base m c i → (∀ s ∈ c.ranges, Off G.base s) → r 0 = pool i + 8#64 →
    r 3 = chunkType → r 1 = c.box →
    Leads G.p G.lib ⟨0x49b760#64, r, f, m, fs⟩
      (Gave G ⟨0x49b760#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] c.ranges G.fee fun _ _ => True)
  /-- `selectnbrecv` may receive a chunk. It stores its address at RAX. -/
  receive : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (i : Nat), i < 4 →
    Ready G S r m [(r 4 + 8#64, 16), (r 0, 8)] [] G.deep 0 → Within S.I (pool i, 8) →
    r 3 = readLE S.start (pool i) 8 → Owned (reads G.p) (writes G.p) 8 (r 0, 8) →
    Leads G.p G.lib ⟨0x419120#64, r, f, m, fs⟩
      (Returned G ⟨0x419120#64, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 8)] 0 fun q heap =>
        q 0 &&& 255#64 ≠ 0#64 →
          ∃ c, NewChunk G.base m heap c i ∧ readLE heap (r 0) 8 = c.box)
  /-- `Pool.Get` returns a chunk. -/
  get : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (i : Nat), i < 4 →
    Ready G S r m [(r 4 + 8#64, 8)] [] G.deep (G.fee + 2 * chunkSize i) →
    r 0 = pool i + 8#64 →
    Leads G.p G.lib ⟨0x49b820#64, r, f, m, fs⟩
      (Returned G ⟨0x49b820#64, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (G.fee + 2 * chunkSize i)
        fun q heap => q 0 = chunkType ∧ ∃ c, NewChunk G.base m heap c i ∧ q 3 = c.box)
  /-- `Pool.Get` returns a script buffer without chunks. -/
  getArena : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 8)] [] G.deep G.fee → r 0 = arenaPool →
    Leads G.p G.lib ⟨0x49b820#64, r, f, m, fs⟩
      (Returned G ⟨0x49b820#64, r, f, m, fs⟩ [(r 4 + 8#64, 8)] G.fee fun q heap =>
        q 0 = arenaType ∧ ∃ d cap, BlankArena G.base heap (q 3) d cap ∧
          Fresh G.base m heap [] (q 3, 72) ∧ Fresh G.base m heap [] (d, 8 * cap) ∧
            Apart (q 3, 72) (d, 8 * cap))
  /-- `Pool.Put` takes a script buffer without chunks. -/
  putArena : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (a d : Word)
    (cap : Nat),
    Ready G S r m [(r 4 + 8#64, 24), (a, 72), (d, 8 * cap)] [] G.deep G.fee →
    BlankArena G.base m a d cap → Off G.base (a, 72) → Off G.base (d, 8 * cap) →
    r 0 = arenaPool → r 3 = arenaType → r 1 = a →
    Leads G.p G.lib ⟨0x49b760#64, r, f, m, fs⟩
      (Gave G ⟨0x49b760#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] [(a, 72), (d, 8 * cap)] G.fee
        fun _ _ => True)
  /-- `selectnbrecv` may receive a small buffer. It stores the slice at RAX. -/
  receiveBuffer : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 16), (r 0, 24)] [] G.deep 0 → Within S.I (bufferChannel, 8) →
    r 3 = readLE S.start bufferChannel 8 → Owned (reads G.p) (writes G.p) 8 (r 0, 24) →
    Leads G.p G.lib ⟨0x419120#64, r, f, m, fs⟩
      (Returned G ⟨0x419120#64, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 24)] 0 fun q heap =>
        q 0 &&& 255#64 ≠ 0#64 →
          ∃ d, readLE heap (r 0) 8 = d ∧ readLE heap (r 0 + 16#64) 8 = 8#64 ∧
            Fresh G.base m heap [] (d, 8) ∧ Owned (reads G.p) (writes G.p) 1 (d, 8))
  /-- `selectnbsend` sends the small buffer whose slice is at RBX. -/
  sendBuffer : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d : Word),
    Ready G S r m [(r 4 + 8#64, 16), (d, 8)] [(r 3, 24)] G.deep G.fee →
    Within S.I (bufferChannel, 8) → r 0 = readLE S.start bufferChannel 8 →
    Shown (reads G.p) 8 (r 3, 24) → readLE m (r 3) 8 = d → readLE m (r 3 + 16#64) 8 = 8#64 →
    Owned (reads G.p) (writes G.p) 1 (d, 8) → Off G.base (d, 8) →
    Leads G.p G.lib ⟨0x4190e0#64, r, f, m, fs⟩
      (Sent G ⟨0x4190e0#64, r, f, m, fs⟩ [(r 4 + 8#64, 16)] [(d, 8)])

end BtcLean.Impl.ISA.X86.BtcdDecode
