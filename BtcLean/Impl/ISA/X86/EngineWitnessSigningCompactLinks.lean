import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactReply

/-!
  # The saved BP and CompactSize link

  Checked claims:
  * The saves and scratch stores preserve the return word.
  * Both BP and the link lie beyond the SHA argument spills.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The caller's BP and the return link lie immediately above the
whole outgoing spill area. -/
def CompactLinks (sp link bp : Word) (m : Memory) : Prop :=
  readLE m (sp + 8 + 32) 8 = bp ∧ readLE m (sp + 8 + 40) 8 = link

private theorem savedWords (m : Memory) (sp bp : Word) :
    CompactLinks sp (readLE m (sp + 8 + 40) 8) bp
      (compactSaved m (sp + 8) bp writerPtr hashPtr buffer) := by
  unfold CompactLinks compactSaved
  simp (disch := apply DisjointRead.atOffsets; decide) only
    [DisjointRead.read_store, Scan.read_eight, and_true]

private theorem limits (entry : CompactEntry sp link n s)
    (k : Word) (lo : 32 ≤ k.toNat) (hi : k.toNat ≤ 40) :
    (sp + 8 + k).toNat = sp.toNat + 8 + k.toNat ∧ 32 ≤ k.toNat ∧
      (sp + 8 + k).toNat + 8 ≤ 0x9000 := by
  have bound := entry.room.2.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  rw [BitVec.toNat_add_of_lt (by omega : (sp + 8).toNat + k.toNat < 2 ^ 64)]
  omega

/-- The caller link and saved BP survive both the scratch stores and
the push of the branch-specific return word. -/
theorem CompactSend.links (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) : CompactLinks sp link (s.regs 5) t.mem := by
  let m := compactSaved s.mem (sp + 8) (s.regs 5) writerPtr hashPtr buffer
  have same (k : Word) (lo : 32 ≤ k.toNat) (hi : k.toNat ≤ 40) :
      readLE t.mem (sp + 8 + k) 8 = readLE m (sp + 8 + k) 8 := by
    obtain ⟨pos, _, upper⟩ := limits entry k lo hi
    have base : 0x9000 ≤ buffer.toNat := by decide
    have gap : DisjointRead sp 8 (sp + 8 + k) 8 :=
      separate (by omega) (by omega) (.inl (by omega))
    rw [sent.mem, compactPush, gap.read_store,
      compactBytes_frame _ _ _ _ _ (separate (by decide) (by omega) (.inr (upper.trans base)))]
  rw [CompactLinks, same _ (by decide) (by decide), same _ (by decide) (by decide)]
  have ret := entry.saved.1
  rw [entry.caller.1] at ret
  exact ⟨(savedWords _ _ _).1, (savedWords _ _ _).2.trans ret⟩

/-- All four possible writer spills end before the saved caller pair. -/
theorem CompactLinks.after (links : CompactLinks sp link (s.regs 5) m)
    (entry : CompactEntry sp link n s) (frame : StreamFrame m heap sp hashPtr) :
    CompactLinks sp link (s.regs 5) heap := by
  have same (k : Word) (lo : 32 ≤ k.toNat) (hi : k.toNat ≤ 40) :
      readLE heap (sp + 8 + k) 8 = readLE m (sp + 8 + k) 8 := by
    obtain ⟨pos, _, upper⟩ := limits entry k lo hi
    have base : 0x9000 ≤ hashPtr.toNat := by decide
    have start := entry.room.1
    have low : (0x7000 : Word).toNat + shaScratch sp = sp.toNat := by
      change 0x7000 + (sp.toNat - 0x7000) = _
      omega
    have off : (sp + 8).toNat = sp.toNat + 8 :=
      BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
    exact frame _ _ (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by decide) (by omega) (.inr (upper.trans base)))
  rw [CompactLinks, same _ (by decide) (by decide), same _ (by decide) (by decide)]
  exact links

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
