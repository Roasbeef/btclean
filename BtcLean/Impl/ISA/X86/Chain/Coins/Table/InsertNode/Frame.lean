import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The frame of the function that adds an entry to a coin cache on x86-64

`_M_insert_unique_node` saves five registers. It keeps the table in RBX and the node in R12.

Checked claims:

* `InsertFrame.copied`: the frame survives a step that leaves its words alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Entry copy_slice fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame of the function, with the table of the cache at `v` and the node of `e`. -/
structure InsertFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (e : Entry) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H fs heap
  /-- The table. -/
  u3 : u 3 = v + 368#64
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The node. -/
  u12 : u 12 = e.node
  /-- The register that the function does not use. -/
  u15 : u 15 = r 15
  /-- The direction flag. -/
  df : Forward u
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 8#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 16#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 24#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 32#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 40#64) 8 = r 3
  /-- The guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v : Word} {e : Entry}
  {r u w : Nat → Word} {m heap out : Memory}

/-- The frame after a step that leaves its words alone. -/
theorem InsertFrame.copied (h : InsertFrame p lib H fs v e r u m heap)
    (same : Frozen (user p) heap out) (copy : Copy heap out (r 4 - 48#64) (r 4 - 48#64) 56)
    (kept : Keeps [3, 4, 12, 15] w u) (df : Forward w) :
    InsertFrame p lib H fs v e r w m out := by
  obtain ⟨setting, u3, u4, u12, u15, -, back, s14, s13, s12, s5, s3, sg⟩ := h
  have guard := fixed_copy (p := user p) same setting.host.guardFixed
  have slot (k : Nat) (a : Word) (eq : r 4 - 48#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 56) :
      readLE out a 8 = readLE heap a 8 :=
    eq ▸ read_copied (copy_slice copy (o := k) (k := 8) fit)
  exact ⟨setting.frozen same, (kept 3 (by decide)).trans u3, (kept 4 (by decide)).trans u4,
    (kept 12 (by decide)).trans u12, (kept 15 (by decide)).trans u15, df,
    (slot 48 _ (by bv_omega) (by omega)).trans back,
    (slot 40 _ (by bv_omega) (by omega)).trans s14,
    (slot 32 _ (by bv_omega) (by omega)).trans s13,
    (slot 24 _ (by bv_omega) (by omega)).trans s12,
    (slot 16 _ (by bv_omega) (by omega)).trans s5,
    (slot 8 _ (by bv_omega) (by omega)).trans s3,
    ((slot 0 _ (by simp) (by omega)).trans sg).trans (read_copied guard).symm⟩

end BtcLean.Impl.ISA.X86.Chain
