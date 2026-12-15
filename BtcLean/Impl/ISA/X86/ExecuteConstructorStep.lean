import BtcLean.Impl.ISA.X86.ExecuteConstructorCopy

/-!
  # Paired loads and stores in the x86-64 constructor

  Checked claims:
  * After both words have been loaded, their two stores extend
    the reachable copy by exactly two fields.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {src dst : Word}

/-- A pair load reads two unchanged inputs. The vector store extends
the checked destination without altering the code image. -/
theorem copyRangeStep {site : Word} {text : Array (BitVec 8)}
    {k : Nat} {pc off hi : Word} {n : Nat} {post : State → Prop}
    (code : Mapped site text
      (copyFields m src dst n))
    (safe : DisjointRead dst (8 * k) site text.size)
    (apart : DisjointRead dst (8 * k) src (8 * k))
    (read : UserSpan p.readable src (8 * k)) (write : UserSpan p.writable dst (8 * k))
    (index : off = word (8 * n)) (high : hi = word (8 * (n + 1))) (fit : n + 2 ≤ k)
    (frame : Framed m (copyFields m src dst n) dst (8 * k))
    (go : Mapped site text
      (copyFields m src dst (n + 2)) →
      CheckedArrives p ⟨pc, r, f, copyFields m src dst (n + 2), fs⟩ post) :
    UserSpan p.readable (src + off) 16 ∧ UserSpan p.writable (dst + off) 16 ∧
      CheckedArrives p ⟨pc, r, f,
        storeLE 8 (storeLE 8 (copyFields m src dst n) (dst + off)
          (readLE (copyFields m src dst n) (src + off) 8)) (dst + hi)
          (readLE (copyFields m src dst n) (src + hi) 8), fs⟩ post := by
  subst off hi
  have room : 8 * n + 16 ≤ (8 * k) := by omega
  have first := frame _ _ (apart.flip.storeField (8 * n) 8 (by omega)).flip
  have second := frame _ _ (apart.flip.storeField (8 * (n + 1)) 8 (by omega)).flip
  refine ⟨read.field _ _ room, write.field _ _ room, ?_⟩
  rw [first, second]
  apply go
  rw [show n + 2 = n + 1 + 1 by omega, copyFields, copyFields]
  exact (code.afterStore 8 _ (safe.storeField (8 * n) 8 (by omega))).afterStore 8 _
    (safe.storeField (8 * (n + 1)) 8 (by omega))

/-- The constructor's seven pairs fill the original fourteen-word record. -/
theorem copyStep {pc off hi : Word} {n : Nat} {post : State → Prop}
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier
      (copyFields m src dst n))
    (safe : DisjointRead dst 112 btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (apart : DisjointRead dst 112 src 112)
    (read : UserSpan p.readable src 112) (write : UserSpan p.writable dst 112)
    (index : off = word (8 * n)) (high : hi = word (8 * (n + 1))) (fit : n + 2 ≤ 14)
    (go : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier
      (copyFields m src dst (n + 2)) →
      CheckedArrives p ⟨pc, r, f, copyFields m src dst (n + 2), fs⟩ post) :
    UserSpan p.readable (src + off) 16 ∧ UserSpan p.writable (dst + off) 16 ∧
      CheckedArrives p ⟨pc, r, f,
        storeLE 8 (storeLE 8 (copyFields m src dst n) (dst + off)
          (readLE (copyFields m src dst n) (src + off) 8)) (dst + hi)
          (readLE (copyFields m src dst n) (src + hi) 8), fs⟩ post :=
  copyRangeStep (k := 14) code safe apart read write index high fit
    (copyFields_framed _ _ _ n (by omega)) go

end BtcLean.Impl.ISA.X86.Execute
