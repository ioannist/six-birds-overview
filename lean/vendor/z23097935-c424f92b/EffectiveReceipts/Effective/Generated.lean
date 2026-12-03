import EffectiveReceipts.Oracle.Primitive

/-! GENERATED from experiments/phase2/{syntax,primitives,kernel,checker,indices}.py.
Every node is an actual total primitive syntax term. Node names are shared
storage labels, not machine indices. The root index programs compute the
frozen Code.encode values when run; no opaque compiler index is installed. -/
namespace EffectiveReceipts.Effective.Generated
open OracleCode

def n0 : Prim := .zero
theorem n0_pure : n0.noAsk=true := by simp only [n0,Prim.noAsk] <;> rfl
def n1 : Prim := .succ
theorem n1_pure : n1.noAsk=true := by simp only [n1,Prim.noAsk] <;> rfl
def n2 : Prim := .left
theorem n2_pure : n2.noAsk=true := by simp only [n2,Prim.noAsk] <;> rfl
def n3 : Prim := .right
theorem n3_pure : n3.noAsk=true := by simp only [n3,Prim.noAsk] <;> rfl
def n4 : Prim := .ask
def n5 : Prim := .pair n2 n3
theorem n5_pure : n5.noAsk=true := by simp only [n5,Prim.noAsk,n2_pure,n3_pure] <;> rfl
def n6 : Prim := .comp n1 n0
theorem n6_pure : n6.noAsk=true := by simp only [n6,Prim.noAsk,n1_pure,n0_pure] <;> rfl
def n7 : Prim := .comp n2 n3
theorem n7_pure : n7.noAsk=true := by simp only [n7,Prim.noAsk,n2_pure,n3_pure] <;> rfl
def n8 : Prim := .prec n0 n7
theorem n8_pure : n8.noAsk=true := by simp only [n8,Prim.noAsk,n0_pure,n7_pure] <;> rfl
def n9 : Prim := .pair n0 n5
theorem n9_pure : n9.noAsk=true := by simp only [n9,Prim.noAsk,n0_pure,n5_pure] <;> rfl
def n10 : Prim := .comp n8 n9
theorem n10_pure : n10.noAsk=true := by simp only [n10,Prim.noAsk,n8_pure,n9_pure] <;> rfl
def n11 : Prim := .prec n0 n6
theorem n11_pure : n11.noAsk=true := by simp only [n11,Prim.noAsk,n0_pure,n6_pure] <;> rfl
def n12 : Prim := .comp n11 n9
theorem n12_pure : n12.noAsk=true := by simp only [n12,Prim.noAsk,n11_pure,n9_pure] <;> rfl
def n13 : Prim := .prec n6 n0
theorem n13_pure : n13.noAsk=true := by simp only [n13,Prim.noAsk,n6_pure,n0_pure] <;> rfl
def n14 : Prim := .comp n13 n9
theorem n14_pure : n14.noAsk=true := by simp only [n14,Prim.noAsk,n13_pure,n9_pure] <;> rfl
def n15 : Prim := .comp n3 n3
theorem n15_pure : n15.noAsk=true := by simp only [n15,Prim.noAsk,n3_pure,n3_pure] <;> rfl
def n16 : Prim := .comp n1 n15
theorem n16_pure : n16.noAsk=true := by simp only [n16,Prim.noAsk,n1_pure,n15_pure] <;> rfl
def n17 : Prim := .prec n5 n16
theorem n17_pure : n17.noAsk=true := by simp only [n17,Prim.noAsk,n5_pure,n16_pure] <;> rfl
def n18 : Prim := .comp n10 n15
theorem n18_pure : n18.noAsk=true := by simp only [n18,Prim.noAsk,n10_pure,n15_pure] <;> rfl
def n19 : Prim := .prec n5 n18
theorem n19_pure : n19.noAsk=true := by simp only [n19,Prim.noAsk,n5_pure,n18_pure] <;> rfl
def n20 : Prim := .pair n2 n15
theorem n20_pure : n20.noAsk=true := by simp only [n20,Prim.noAsk,n2_pure,n15_pure] <;> rfl
def n21 : Prim := .comp n17 n20
theorem n21_pure : n21.noAsk=true := by simp only [n21,Prim.noAsk,n17_pure,n20_pure] <;> rfl
def n22 : Prim := .prec n0 n21
theorem n22_pure : n22.noAsk=true := by simp only [n22,Prim.noAsk,n0_pure,n21_pure] <;> rfl
def n23 : Prim := .comp n2 n15
theorem n23_pure : n23.noAsk=true := by simp only [n23,Prim.noAsk,n2_pure,n15_pure] <;> rfl
def n24 : Prim := .comp n3 n15
theorem n24_pure : n24.noAsk=true := by simp only [n24,Prim.noAsk,n3_pure,n15_pure] <;> rfl
def n25 : Prim := .pair n0 n0
theorem n25_pure : n25.noAsk=true := by simp only [n25,Prim.noAsk,n0_pure,n0_pure] <;> rfl
def n26 : Prim := .pair n23 n24
theorem n26_pure : n26.noAsk=true := by simp only [n26,Prim.noAsk,n23_pure,n24_pure] <;> rfl
def n27 : Prim := .comp n17 n26
theorem n27_pure : n27.noAsk=true := by simp only [n27,Prim.noAsk,n17_pure,n26_pure] <;> rfl
def n28 : Prim := .comp n14 n24
theorem n28_pure : n28.noAsk=true := by simp only [n28,Prim.noAsk,n14_pure,n24_pure] <;> rfl
def n29 : Prim := .pair n27 n28
theorem n29_pure : n29.noAsk=true := by simp only [n29,Prim.noAsk,n27_pure,n28_pure] <;> rfl
def n30 : Prim := .prec n25 n29
theorem n30_pure : n30.noAsk=true := by simp only [n30,Prim.noAsk,n25_pure,n29_pure] <;> rfl
def n31 : Prim := .comp n30 n9
theorem n31_pure : n31.noAsk=true := by simp only [n31,Prim.noAsk,n30_pure,n9_pure] <;> rfl
def n32 : Prim := .comp n2 n31
theorem n32_pure : n32.noAsk=true := by simp only [n32,Prim.noAsk,n2_pure,n31_pure] <;> rfl
def n33 : Prim := .comp n3 n31
theorem n33_pure : n33.noAsk=true := by simp only [n33,Prim.noAsk,n3_pure,n31_pure] <;> rfl
def n34 : Prim := .pair n5 n5
theorem n34_pure : n34.noAsk=true := by simp only [n34,Prim.noAsk,n5_pure,n5_pure] <;> rfl
def n35 : Prim := .comp n17 n34
theorem n35_pure : n35.noAsk=true := by simp only [n35,Prim.noAsk,n17_pure,n34_pure] <;> rfl
def n36 : Prim := .comp n35 n15
theorem n36_pure : n36.noAsk=true := by simp only [n36,Prim.noAsk,n35_pure,n15_pure] <;> rfl
def n37 : Prim := .prec n6 n36
theorem n37_pure : n37.noAsk=true := by simp only [n37,Prim.noAsk,n6_pure,n36_pure] <;> rfl
def n38 : Prim := .comp n37 n9
theorem n38_pure : n38.noAsk=true := by simp only [n38,Prim.noAsk,n37_pure,n9_pure] <;> rfl
def n39 : Prim := .comp n32 n15
theorem n39_pure : n39.noAsk=true := by simp only [n39,Prim.noAsk,n32_pure,n15_pure] <;> rfl
def n40 : Prim := .prec n5 n39
theorem n40_pure : n40.noAsk=true := by simp only [n40,Prim.noAsk,n5_pure,n39_pure] <;> rfl
def n41 : Prim := .comp n33 n40
theorem n41_pure : n41.noAsk=true := by simp only [n41,Prim.noAsk,n33_pure,n40_pure] <;> rfl
def n42 : Prim := .comp n41 n5
theorem n42_pure : n42.noAsk=true := by simp only [n42,Prim.noAsk,n41_pure,n5_pure] <;> rfl
def n43 : Prim := .comp n38 n3
theorem n43_pure : n43.noAsk=true := by simp only [n43,Prim.noAsk,n38_pure,n3_pure] <;> rfl
def n44 : Prim := .pair n2 n43
theorem n44_pure : n44.noAsk=true := by simp only [n44,Prim.noAsk,n2_pure,n43_pure] <;> rfl
def n45 : Prim := .comp n17 n44
theorem n45_pure : n45.noAsk=true := by simp only [n45,Prim.noAsk,n17_pure,n44_pure] <;> rfl
def n46 : Prim := .comp n2 n2
theorem n46_pure : n46.noAsk=true := by simp only [n46,Prim.noAsk,n2_pure,n2_pure] <;> rfl
def n47 : Prim := .prec n0 n46
theorem n47_pure : n47.noAsk=true := by simp only [n47,Prim.noAsk,n0_pure,n46_pure] <;> rfl
def n48 : Prim := .comp n12 n42
theorem n48_pure : n48.noAsk=true := by simp only [n48,Prim.noAsk,n12_pure,n42_pure] <;> rfl
def n49 : Prim := .pair n5 n48
theorem n49_pure : n49.noAsk=true := by simp only [n49,Prim.noAsk,n5_pure,n48_pure] <;> rfl
def n50 : Prim := .comp n47 n49
theorem n50_pure : n50.noAsk=true := by simp only [n50,Prim.noAsk,n47_pure,n49_pure] <;> rfl
def n51 : Prim := .comp n14 n42
theorem n51_pure : n51.noAsk=true := by simp only [n51,Prim.noAsk,n14_pure,n42_pure] <;> rfl
def n52 : Prim := .comp n45 n2
theorem n52_pure : n52.noAsk=true := by simp only [n52,Prim.noAsk,n45_pure,n2_pure] <;> rfl
def n53 : Prim := .prec n0 n52
theorem n53_pure : n53.noAsk=true := by simp only [n53,Prim.noAsk,n0_pure,n52_pure] <;> rfl
def n54 : Prim := .comp n12 n51
theorem n54_pure : n54.noAsk=true := by simp only [n54,Prim.noAsk,n12_pure,n51_pure] <;> rfl
def n55 : Prim := .pair n5 n54
theorem n55_pure : n55.noAsk=true := by simp only [n55,Prim.noAsk,n5_pure,n54_pure] <;> rfl
def n56 : Prim := .comp n53 n55
theorem n56_pure : n56.noAsk=true := by simp only [n56,Prim.noAsk,n53_pure,n55_pure] <;> rfl
def n57 : Prim := .pair n50 n56
theorem n57_pure : n57.noAsk=true := by simp only [n57,Prim.noAsk,n50_pure,n56_pure] <;> rfl
def n58 : Prim := .comp n17 n57
theorem n58_pure : n58.noAsk=true := by simp only [n58,Prim.noAsk,n17_pure,n57_pure] <;> rfl
def n59 : Prim := .comp n2 n5
theorem n59_pure : n59.noAsk=true := by simp only [n59,Prim.noAsk,n2_pure,n5_pure] <;> rfl
def n60 : Prim := .comp n3 n5
theorem n60_pure : n60.noAsk=true := by simp only [n60,Prim.noAsk,n3_pure,n5_pure] <;> rfl
def n61 : Prim := .comp n2 n60
theorem n61_pure : n61.noAsk=true := by simp only [n61,Prim.noAsk,n2_pure,n60_pure] <;> rfl
def n62 : Prim := .comp n3 n60
theorem n62_pure : n62.noAsk=true := by simp only [n62,Prim.noAsk,n3_pure,n60_pure] <;> rfl
def n63 : Prim := .comp n32 n59
theorem n63_pure : n63.noAsk=true := by simp only [n63,Prim.noAsk,n32_pure,n59_pure] <;> rfl
def n64 : Prim := .comp n32 n61
theorem n64_pure : n64.noAsk=true := by simp only [n64,Prim.noAsk,n32_pure,n61_pure] <;> rfl
def n65 : Prim := .comp n33 n59
theorem n65_pure : n65.noAsk=true := by simp only [n65,Prim.noAsk,n33_pure,n59_pure] <;> rfl
def n66 : Prim := .comp n14 n65
theorem n66_pure : n66.noAsk=true := by simp only [n66,Prim.noAsk,n14_pure,n65_pure] <;> rfl
def n67 : Prim := .comp n33 n61
theorem n67_pure : n67.noAsk=true := by simp only [n67,Prim.noAsk,n33_pure,n61_pure] <;> rfl
def n68 : Prim := .comp n12 n66
theorem n68_pure : n68.noAsk=true := by simp only [n68,Prim.noAsk,n12_pure,n66_pure] <;> rfl
def n69 : Prim := .comp n12 n67
theorem n69_pure : n69.noAsk=true := by simp only [n69,Prim.noAsk,n12_pure,n67_pure] <;> rfl
def n70 : Prim := .pair n68 n69
theorem n70_pure : n70.noAsk=true := by simp only [n70,Prim.noAsk,n68_pure,n69_pure] <;> rfl
def n71 : Prim := .comp n17 n70
theorem n71_pure : n71.noAsk=true := by simp only [n71,Prim.noAsk,n17_pure,n70_pure] <;> rfl
def n72 : Prim := .comp n12 n71
theorem n72_pure : n72.noAsk=true := by simp only [n72,Prim.noAsk,n12_pure,n71_pure] <;> rfl
def n73 : Prim := .comp n12 n62
theorem n73_pure : n73.noAsk=true := by simp only [n73,Prim.noAsk,n12_pure,n62_pure] <;> rfl
def n74 : Prim := .comp n12 n72
theorem n74_pure : n74.noAsk=true := by simp only [n74,Prim.noAsk,n12_pure,n72_pure] <;> rfl
def n75 : Prim := .pair n73 n74
theorem n75_pure : n75.noAsk=true := by simp only [n75,Prim.noAsk,n73_pure,n74_pure] <;> rfl
def n76 : Prim := .comp n22 n75
theorem n76_pure : n76.noAsk=true := by simp only [n76,Prim.noAsk,n22_pure,n75_pure] <;> rfl
def n77 : Prim := .pair n64 n76
theorem n77_pure : n77.noAsk=true := by simp only [n77,Prim.noAsk,n64_pure,n76_pure] <;> rfl
def n78 : Prim := .pair n63 n77
theorem n78_pure : n78.noAsk=true := by simp only [n78,Prim.noAsk,n63_pure,n77_pure] <;> rfl
def n79 : Prim := .pair n3 n6
theorem n79_pure : n79.noAsk=true := by simp only [n79,Prim.noAsk,n3_pure,n6_pure] <;> rfl
def n80 : Prim := .pair n2 n79
theorem n80_pure : n80.noAsk=true := by simp only [n80,Prim.noAsk,n2_pure,n79_pure] <;> rfl
def n81 : Prim := .comp n78 n15
theorem n81_pure : n81.noAsk=true := by simp only [n81,Prim.noAsk,n78_pure,n15_pure] <;> rfl
def n82 : Prim := .prec n80 n81
theorem n82_pure : n82.noAsk=true := by simp only [n82,Prim.noAsk,n80_pure,n81_pure] <;> rfl
def n83 : Prim := .pair n5 n2
theorem n83_pure : n83.noAsk=true := by simp only [n83,Prim.noAsk,n5_pure,n2_pure] <;> rfl
def n84 : Prim := .comp n82 n83
theorem n84_pure : n84.noAsk=true := by simp only [n84,Prim.noAsk,n82_pure,n83_pure] <;> rfl
def n85 : Prim := .comp n62 n84
theorem n85_pure : n85.noAsk=true := by simp only [n85,Prim.noAsk,n62_pure,n84_pure] <;> rfl
def n86 : Prim := .comp n1 n5
theorem n86_pure : n86.noAsk=true := by simp only [n86,Prim.noAsk,n1_pure,n5_pure] <;> rfl
def n87 : Prim := .comp n2 n10
theorem n87_pure : n87.noAsk=true := by simp only [n87,Prim.noAsk,n2_pure,n10_pure] <;> rfl
def n88 : Prim := .comp n3 n10
theorem n88_pure : n88.noAsk=true := by simp only [n88,Prim.noAsk,n3_pure,n10_pure] <;> rfl
def n89 : Prim := .comp n87 n7
theorem n89_pure : n89.noAsk=true := by simp only [n89,Prim.noAsk,n87_pure,n7_pure] <;> rfl
def n90 : Prim := .comp n88 n7
theorem n90_pure : n90.noAsk=true := by simp only [n90,Prim.noAsk,n88_pure,n7_pure] <;> rfl
def n91 : Prim := .comp n10 n89
theorem n91_pure : n91.noAsk=true := by simp only [n91,Prim.noAsk,n10_pure,n89_pure] <;> rfl
def n92 : Prim := .comp n2 n91
theorem n92_pure : n92.noAsk=true := by simp only [n92,Prim.noAsk,n2_pure,n91_pure] <;> rfl
def n93 : Prim := .comp n3 n91
theorem n93_pure : n93.noAsk=true := by simp only [n93,Prim.noAsk,n3_pure,n91_pure] <;> rfl
def n94 : Prim := .pair n6 n0
theorem n94_pure : n94.noAsk=true := by simp only [n94,Prim.noAsk,n6_pure,n0_pure] <;> rfl
def n95 : Prim := .pair n0 n94
theorem n95_pure : n95.noAsk=true := by simp only [n95,Prim.noAsk,n0_pure,n94_pure] <;> rfl
def n96 : Prim := .pair n92 n95
theorem n96_pure : n96.noAsk=true := by simp only [n96,Prim.noAsk,n92_pure,n95_pure] <;> rfl
def n97 : Prim := .comp n19 n96
theorem n97_pure : n97.noAsk=true := by simp only [n97,Prim.noAsk,n19_pure,n96_pure] <;> rfl
def n98 : Prim := .comp n14 n97
theorem n98_pure : n98.noAsk=true := by simp only [n98,Prim.noAsk,n14_pure,n97_pure] <;> rfl
def n99 : Prim := .pair n93 n0
theorem n99_pure : n99.noAsk=true := by simp only [n99,Prim.noAsk,n93_pure,n0_pure] <;> rfl
def n100 : Prim := .comp n19 n99
theorem n100_pure : n100.noAsk=true := by simp only [n100,Prim.noAsk,n19_pure,n99_pure] <;> rfl
def n101 : Prim := .pair n0 n93
theorem n101_pure : n101.noAsk=true := by simp only [n101,Prim.noAsk,n0_pure,n93_pure] <;> rfl
def n102 : Prim := .comp n19 n101
theorem n102_pure : n102.noAsk=true := by simp only [n102,Prim.noAsk,n19_pure,n101_pure] <;> rfl
def n103 : Prim := .pair n100 n102
theorem n103_pure : n103.noAsk=true := by simp only [n103,Prim.noAsk,n100_pure,n102_pure] <;> rfl
def n104 : Prim := .comp n17 n103
theorem n104_pure : n104.noAsk=true := by simp only [n104,Prim.noAsk,n17_pure,n103_pure] <;> rfl
def n105 : Prim := .comp n14 n104
theorem n105_pure : n105.noAsk=true := by simp only [n105,Prim.noAsk,n14_pure,n104_pure] <;> rfl
def n106 : Prim := .comp n12 n98
theorem n106_pure : n106.noAsk=true := by simp only [n106,Prim.noAsk,n12_pure,n98_pure] <;> rfl
def n107 : Prim := .comp n12 n105
theorem n107_pure : n107.noAsk=true := by simp only [n107,Prim.noAsk,n12_pure,n105_pure] <;> rfl
def n108 : Prim := .pair n106 n107
theorem n108_pure : n108.noAsk=true := by simp only [n108,Prim.noAsk,n106_pure,n107_pure] <;> rfl
def n109 : Prim := .comp n22 n108
theorem n109_pure : n109.noAsk=true := by simp only [n109,Prim.noAsk,n22_pure,n108_pure] <;> rfl
def n110 : Prim := .pair n6 n94
theorem n110_pure : n110.noAsk=true := by simp only [n110,Prim.noAsk,n6_pure,n94_pure] <;> rfl
def n111 : Prim := .pair n110 n92
theorem n111_pure : n111.noAsk=true := by simp only [n111,Prim.noAsk,n110_pure,n92_pure] <;> rfl
def n112 : Prim := .comp n19 n111
theorem n112_pure : n112.noAsk=true := by simp only [n112,Prim.noAsk,n19_pure,n111_pure] <;> rfl
def n113 : Prim := .comp n14 n112
theorem n113_pure : n113.noAsk=true := by simp only [n113,Prim.noAsk,n14_pure,n112_pure] <;> rfl
def n114 : Prim := .pair n94 n6
theorem n114_pure : n114.noAsk=true := by simp only [n114,Prim.noAsk,n94_pure,n6_pure] <;> rfl
def n115 : Prim := .pair n92 n114
theorem n115_pure : n115.noAsk=true := by simp only [n115,Prim.noAsk,n92_pure,n114_pure] <;> rfl
def n116 : Prim := .comp n19 n115
theorem n116_pure : n116.noAsk=true := by simp only [n116,Prim.noAsk,n19_pure,n115_pure] <;> rfl
def n117 : Prim := .comp n14 n116
theorem n117_pure : n117.noAsk=true := by simp only [n117,Prim.noAsk,n14_pure,n116_pure] <;> rfl
def n118 : Prim := .comp n12 n113
theorem n118_pure : n118.noAsk=true := by simp only [n118,Prim.noAsk,n12_pure,n113_pure] <;> rfl
def n119 : Prim := .comp n12 n117
theorem n119_pure : n119.noAsk=true := by simp only [n119,Prim.noAsk,n12_pure,n117_pure] <;> rfl
def n120 : Prim := .pair n118 n119
theorem n120_pure : n120.noAsk=true := by simp only [n120,Prim.noAsk,n118_pure,n119_pure] <;> rfl
def n121 : Prim := .comp n22 n120
theorem n121_pure : n121.noAsk=true := by simp only [n121,Prim.noAsk,n22_pure,n120_pure] <;> rfl
def n122 : Prim := .comp n12 n89
theorem n122_pure : n122.noAsk=true := by simp only [n122,Prim.noAsk,n12_pure,n89_pure] <;> rfl
def n123 : Prim := .pair n94 n94
theorem n123_pure : n123.noAsk=true := by simp only [n123,Prim.noAsk,n94_pure,n94_pure] <;> rfl
def n124 : Prim := .pair n92 n123
theorem n124_pure : n124.noAsk=true := by simp only [n124,Prim.noAsk,n92_pure,n123_pure] <;> rfl
def n125 : Prim := .comp n19 n124
theorem n125_pure : n125.noAsk=true := by simp only [n125,Prim.noAsk,n19_pure,n124_pure] <;> rfl
def n126 : Prim := .pair n123 n92
theorem n126_pure : n126.noAsk=true := by simp only [n126,Prim.noAsk,n123_pure,n92_pure] <;> rfl
def n127 : Prim := .comp n19 n126
theorem n127_pure : n127.noAsk=true := by simp only [n127,Prim.noAsk,n19_pure,n126_pure] <;> rfl
def n128 : Prim := .pair n125 n127
theorem n128_pure : n128.noAsk=true := by simp only [n128,Prim.noAsk,n125_pure,n127_pure] <;> rfl
def n129 : Prim := .comp n17 n128
theorem n129_pure : n129.noAsk=true := by simp only [n129,Prim.noAsk,n17_pure,n128_pure] <;> rfl
def n130 : Prim := .comp n14 n129
theorem n130_pure : n130.noAsk=true := by simp only [n130,Prim.noAsk,n14_pure,n129_pure] <;> rfl
def n131 : Prim := .comp n12 n121
theorem n131_pure : n131.noAsk=true := by simp only [n131,Prim.noAsk,n12_pure,n121_pure] <;> rfl
def n132 : Prim := .comp n12 n130
theorem n132_pure : n132.noAsk=true := by simp only [n132,Prim.noAsk,n12_pure,n130_pure] <;> rfl
def n133 : Prim := .pair n131 n132
theorem n133_pure : n133.noAsk=true := by simp only [n133,Prim.noAsk,n131_pure,n132_pure] <;> rfl
def n134 : Prim := .comp n17 n133
theorem n134_pure : n134.noAsk=true := by simp only [n134,Prim.noAsk,n17_pure,n133_pure] <;> rfl
def n135 : Prim := .comp n12 n134
theorem n135_pure : n135.noAsk=true := by simp only [n135,Prim.noAsk,n12_pure,n134_pure] <;> rfl
def n136 : Prim := .comp n12 n109
theorem n136_pure : n136.noAsk=true := by simp only [n136,Prim.noAsk,n12_pure,n109_pure] <;> rfl
def n137 : Prim := .comp n12 n135
theorem n137_pure : n137.noAsk=true := by simp only [n137,Prim.noAsk,n12_pure,n135_pure] <;> rfl
def n138 : Prim := .pair n136 n137
theorem n138_pure : n138.noAsk=true := by simp only [n138,Prim.noAsk,n136_pure,n137_pure] <;> rfl
def n139 : Prim := .comp n17 n138
theorem n139_pure : n139.noAsk=true := by simp only [n139,Prim.noAsk,n17_pure,n138_pure] <;> rfl
def n140 : Prim := .comp n12 n139
theorem n140_pure : n140.noAsk=true := by simp only [n140,Prim.noAsk,n12_pure,n139_pure] <;> rfl
def n141 : Prim := .comp n12 n122
theorem n141_pure : n141.noAsk=true := by simp only [n141,Prim.noAsk,n12_pure,n122_pure] <;> rfl
def n142 : Prim := .comp n12 n140
theorem n142_pure : n142.noAsk=true := by simp only [n142,Prim.noAsk,n12_pure,n140_pure] <;> rfl
def n143 : Prim := .pair n141 n142
theorem n143_pure : n143.noAsk=true := by simp only [n143,Prim.noAsk,n141_pure,n142_pure] <;> rfl
def n144 : Prim := .comp n22 n143
theorem n144_pure : n144.noAsk=true := by simp only [n144,Prim.noAsk,n22_pure,n143_pure] <;> rfl
def n145 : Prim := .comp n2 n93
theorem n145_pure : n145.noAsk=true := by simp only [n145,Prim.noAsk,n2_pure,n93_pure] <;> rfl
def n146 : Prim := .comp n3 n93
theorem n146_pure : n146.noAsk=true := by simp only [n146,Prim.noAsk,n3_pure,n93_pure] <;> rfl
def n147 : Prim := .pair n146 n90
theorem n147_pure : n147.noAsk=true := by simp only [n147,Prim.noAsk,n146_pure,n90_pure] <;> rfl
def n148 : Prim := .comp n1 n147
theorem n148_pure : n148.noAsk=true := by simp only [n148,Prim.noAsk,n1_pure,n147_pure] <;> rfl
def n149 : Prim := .pair n145 n148
theorem n149_pure : n149.noAsk=true := by simp only [n149,Prim.noAsk,n145_pure,n148_pure] <;> rfl
def n150 : Prim := .comp n1 n149
theorem n150_pure : n150.noAsk=true := by simp only [n150,Prim.noAsk,n1_pure,n149_pure] <;> rfl
def n151 : Prim := .pair n93 n90
theorem n151_pure : n151.noAsk=true := by simp only [n151,Prim.noAsk,n93_pure,n90_pure] <;> rfl
def n152 : Prim := .comp n1 n151
theorem n152_pure : n152.noAsk=true := by simp only [n152,Prim.noAsk,n1_pure,n151_pure] <;> rfl
def n153 : Prim := .comp n152 n2
theorem n153_pure : n153.noAsk=true := by simp only [n153,Prim.noAsk,n152_pure,n2_pure] <;> rfl
def n154 : Prim := .prec n0 n153
theorem n154_pure : n154.noAsk=true := by simp only [n154,Prim.noAsk,n0_pure,n153_pure] <;> rfl
def n155 : Prim := .pair n5 n132
theorem n155_pure : n155.noAsk=true := by simp only [n155,Prim.noAsk,n5_pure,n132_pure] <;> rfl
def n156 : Prim := .comp n154 n155
theorem n156_pure : n156.noAsk=true := by simp only [n156,Prim.noAsk,n154_pure,n155_pure] <;> rfl
def n157 : Prim := .comp n14 n130
theorem n157_pure : n157.noAsk=true := by simp only [n157,Prim.noAsk,n14_pure,n130_pure] <;> rfl
def n158 : Prim := .comp n90 n2
theorem n158_pure : n158.noAsk=true := by simp only [n158,Prim.noAsk,n90_pure,n2_pure] <;> rfl
def n159 : Prim := .prec n0 n158
theorem n159_pure : n159.noAsk=true := by simp only [n159,Prim.noAsk,n0_pure,n158_pure] <;> rfl
def n160 : Prim := .comp n12 n157
theorem n160_pure : n160.noAsk=true := by simp only [n160,Prim.noAsk,n12_pure,n157_pure] <;> rfl
def n161 : Prim := .pair n5 n160
theorem n161_pure : n161.noAsk=true := by simp only [n161,Prim.noAsk,n5_pure,n160_pure] <;> rfl
def n162 : Prim := .comp n159 n161
theorem n162_pure : n162.noAsk=true := by simp only [n162,Prim.noAsk,n159_pure,n161_pure] <;> rfl
def n163 : Prim := .pair n156 n162
theorem n163_pure : n163.noAsk=true := by simp only [n163,Prim.noAsk,n156_pure,n162_pure] <;> rfl
def n164 : Prim := .comp n17 n163
theorem n164_pure : n164.noAsk=true := by simp only [n164,Prim.noAsk,n17_pure,n163_pure] <;> rfl
def n165 : Prim := .comp n150 n2
theorem n165_pure : n165.noAsk=true := by simp only [n165,Prim.noAsk,n150_pure,n2_pure] <;> rfl
def n166 : Prim := .prec n0 n165
theorem n166_pure : n166.noAsk=true := by simp only [n166,Prim.noAsk,n0_pure,n165_pure] <;> rfl
def n167 : Prim := .pair n5 n131
theorem n167_pure : n167.noAsk=true := by simp only [n167,Prim.noAsk,n5_pure,n131_pure] <;> rfl
def n168 : Prim := .comp n166 n167
theorem n168_pure : n168.noAsk=true := by simp only [n168,Prim.noAsk,n166_pure,n167_pure] <;> rfl
def n169 : Prim := .comp n14 n121
theorem n169_pure : n169.noAsk=true := by simp only [n169,Prim.noAsk,n14_pure,n121_pure] <;> rfl
def n170 : Prim := .comp n164 n2
theorem n170_pure : n170.noAsk=true := by simp only [n170,Prim.noAsk,n164_pure,n2_pure] <;> rfl
def n171 : Prim := .prec n0 n170
theorem n171_pure : n171.noAsk=true := by simp only [n171,Prim.noAsk,n0_pure,n170_pure] <;> rfl
def n172 : Prim := .comp n12 n169
theorem n172_pure : n172.noAsk=true := by simp only [n172,Prim.noAsk,n12_pure,n169_pure] <;> rfl
def n173 : Prim := .pair n5 n172
theorem n173_pure : n173.noAsk=true := by simp only [n173,Prim.noAsk,n5_pure,n172_pure] <;> rfl
def n174 : Prim := .comp n171 n173
theorem n174_pure : n174.noAsk=true := by simp only [n174,Prim.noAsk,n171_pure,n173_pure] <;> rfl
def n175 : Prim := .pair n168 n174
theorem n175_pure : n175.noAsk=true := by simp only [n175,Prim.noAsk,n168_pure,n174_pure] <;> rfl
def n176 : Prim := .comp n17 n175
theorem n176_pure : n176.noAsk=true := by simp only [n176,Prim.noAsk,n17_pure,n175_pure] <;> rfl
def n177 : Prim := .comp n12 n7
theorem n177_pure : n177.noAsk=true := by simp only [n177,Prim.noAsk,n12_pure,n7_pure] <;> rfl
def n178 : Prim := .comp n12 n15
theorem n178_pure : n178.noAsk=true := by simp only [n178,Prim.noAsk,n12_pure,n15_pure] <;> rfl
def n179 : Prim := .comp n12 n177
theorem n179_pure : n179.noAsk=true := by simp only [n179,Prim.noAsk,n12_pure,n177_pure] <;> rfl
def n180 : Prim := .pair n178 n179
theorem n180_pure : n180.noAsk=true := by simp only [n180,Prim.noAsk,n178_pure,n179_pure] <;> rfl
def n181 : Prim := .comp n22 n180
theorem n181_pure : n181.noAsk=true := by simp only [n181,Prim.noAsk,n22_pure,n180_pure] <;> rfl
def n182 : Prim := .comp n12 n144
theorem n182_pure : n182.noAsk=true := by simp only [n182,Prim.noAsk,n12_pure,n144_pure] <;> rfl
def n183 : Prim := .pair n178 n182
theorem n183_pure : n183.noAsk=true := by simp only [n183,Prim.noAsk,n178_pure,n182_pure] <;> rfl
def n184 : Prim := .comp n22 n183
theorem n184_pure : n184.noAsk=true := by simp only [n184,Prim.noAsk,n22_pure,n183_pure] <;> rfl
def n185 : Prim := .pair n176 n184
theorem n185_pure : n185.noAsk=true := by simp only [n185,Prim.noAsk,n176_pure,n184_pure] <;> rfl
def n186 : Prim := .comp n185 n2
theorem n186_pure : n186.noAsk=true := by simp only [n186,Prim.noAsk,n185_pure,n2_pure] <;> rfl
def n187 : Prim := .prec n0 n186
theorem n187_pure : n187.noAsk=true := by simp only [n187,Prim.noAsk,n0_pure,n186_pure] <;> rfl
def n188 : Prim := .comp n12 n181
theorem n188_pure : n188.noAsk=true := by simp only [n188,Prim.noAsk,n12_pure,n181_pure] <;> rfl
def n189 : Prim := .pair n5 n188
theorem n189_pure : n189.noAsk=true := by simp only [n189,Prim.noAsk,n5_pure,n188_pure] <;> rfl
def n190 : Prim := .comp n187 n189
theorem n190_pure : n190.noAsk=true := by simp only [n190,Prim.noAsk,n187_pure,n189_pure] <;> rfl
def n191 : Prim := .comp n14 n181
theorem n191_pure : n191.noAsk=true := by simp only [n191,Prim.noAsk,n14_pure,n181_pure] <;> rfl
def n192 : Prim := .comp n3 n2
theorem n192_pure : n192.noAsk=true := by simp only [n192,Prim.noAsk,n3_pure,n2_pure] <;> rfl
def n193 : Prim := .prec n0 n192
theorem n193_pure : n193.noAsk=true := by simp only [n193,Prim.noAsk,n0_pure,n192_pure] <;> rfl
def n194 : Prim := .comp n12 n191
theorem n194_pure : n194.noAsk=true := by simp only [n194,Prim.noAsk,n12_pure,n191_pure] <;> rfl
def n195 : Prim := .pair n5 n194
theorem n195_pure : n195.noAsk=true := by simp only [n195,Prim.noAsk,n5_pure,n194_pure] <;> rfl
def n196 : Prim := .comp n193 n195
theorem n196_pure : n196.noAsk=true := by simp only [n196,Prim.noAsk,n193_pure,n195_pure] <;> rfl
def n197 : Prim := .pair n190 n196
theorem n197_pure : n197.noAsk=true := by simp only [n197,Prim.noAsk,n190_pure,n196_pure] <;> rfl
def n198 : Prim := .comp n17 n197
theorem n198_pure : n198.noAsk=true := by simp only [n198,Prim.noAsk,n17_pure,n197_pure] <;> rfl
def n199 : Prim := .pair n5 n0
theorem n199_pure : n199.noAsk=true := by simp only [n199,Prim.noAsk,n5_pure,n0_pure] <;> rfl
def n200 : Prim := .comp n1 n199
theorem n200_pure : n200.noAsk=true := by simp only [n200,Prim.noAsk,n1_pure,n199_pure] <;> rfl
def n201 : Prim := .pair n200 n6
theorem n201_pure : n201.noAsk=true := by simp only [n201,Prim.noAsk,n200_pure,n6_pure] <;> rfl
def n202 : Prim := .comp n198 n20
theorem n202_pure : n202.noAsk=true := by simp only [n202,Prim.noAsk,n198_pure,n20_pure] <;> rfl
def n203 : Prim := .prec n201 n202
theorem n203_pure : n203.noAsk=true := by simp only [n203,Prim.noAsk,n201_pure,n202_pure] <;> rfl
def n204 : Prim := .pair n5 n86
theorem n204_pure : n204.noAsk=true := by simp only [n204,Prim.noAsk,n5_pure,n86_pure] <;> rfl
def n205 : Prim := .comp n203 n204
theorem n205_pure : n205.noAsk=true := by simp only [n205,Prim.noAsk,n203_pure,n204_pure] <;> rfl
def n206 : Prim := .comp n3 n205
theorem n206_pure : n206.noAsk=true := by simp only [n206,Prim.noAsk,n3_pure,n205_pure] <;> rfl
def n207 : Prim := .comp n2 n205
theorem n207_pure : n207.noAsk=true := by simp only [n207,Prim.noAsk,n2_pure,n205_pure] <;> rfl
def n208 : Prim := .comp n14 n207
theorem n208_pure : n208.noAsk=true := by simp only [n208,Prim.noAsk,n14_pure,n207_pure] <;> rfl
def n209 : Prim := .comp n12 n206
theorem n209_pure : n209.noAsk=true := by simp only [n209,Prim.noAsk,n12_pure,n206_pure] <;> rfl
def n210 : Prim := .comp n12 n208
theorem n210_pure : n210.noAsk=true := by simp only [n210,Prim.noAsk,n12_pure,n208_pure] <;> rfl
def n211 : Prim := .pair n209 n210
theorem n211_pure : n211.noAsk=true := by simp only [n211,Prim.noAsk,n209_pure,n210_pure] <;> rfl
def n212 : Prim := .comp n22 n211
theorem n212_pure : n212.noAsk=true := by simp only [n212,Prim.noAsk,n22_pure,n211_pure] <;> rfl
def n213 : Prim := .comp n59 n3
theorem n213_pure : n213.noAsk=true := by simp only [n213,Prim.noAsk,n59_pure,n3_pure] <;> rfl
def n214 : Prim := .comp n61 n3
theorem n214_pure : n214.noAsk=true := by simp only [n214,Prim.noAsk,n61_pure,n3_pure] <;> rfl
def n215 : Prim := .comp n2 n62
theorem n215_pure : n215.noAsk=true := by simp only [n215,Prim.noAsk,n2_pure,n62_pure] <;> rfl
def n216 : Prim := .comp n215 n3
theorem n216_pure : n216.noAsk=true := by simp only [n216,Prim.noAsk,n215_pure,n3_pure] <;> rfl
def n217 : Prim := .comp n3 n62
theorem n217_pure : n217.noAsk=true := by simp only [n217,Prim.noAsk,n3_pure,n62_pure] <;> rfl
def n218 : Prim := .comp n217 n3
theorem n218_pure : n218.noAsk=true := by simp only [n218,Prim.noAsk,n217_pure,n3_pure] <;> rfl
def n219 : Prim := .comp n10 n214
theorem n219_pure : n219.noAsk=true := by simp only [n219,Prim.noAsk,n10_pure,n214_pure] <;> rfl
def n220 : Prim := .comp n2 n219
theorem n220_pure : n220.noAsk=true := by simp only [n220,Prim.noAsk,n2_pure,n219_pure] <;> rfl
def n221 : Prim := .comp n3 n219
theorem n221_pure : n221.noAsk=true := by simp only [n221,Prim.noAsk,n3_pure,n219_pure] <;> rfl
def n222 : Prim := .comp n2 n221
theorem n222_pure : n222.noAsk=true := by simp only [n222,Prim.noAsk,n2_pure,n221_pure] <;> rfl
def n223 : Prim := .comp n3 n221
theorem n223_pure : n223.noAsk=true := by simp only [n223,Prim.noAsk,n3_pure,n221_pure] <;> rfl
def n224 : Prim := .pair n46 n0
theorem n224_pure : n224.noAsk=true := by simp only [n224,Prim.noAsk,n46_pure,n0_pure] <;> rfl
def n225 : Prim := .comp n19 n224
theorem n225_pure : n225.noAsk=true := by simp only [n225,Prim.noAsk,n19_pure,n224_pure] <;> rfl
def n226 : Prim := .pair n0 n46
theorem n226_pure : n226.noAsk=true := by simp only [n226,Prim.noAsk,n0_pure,n46_pure] <;> rfl
def n227 : Prim := .comp n19 n226
theorem n227_pure : n227.noAsk=true := by simp only [n227,Prim.noAsk,n19_pure,n226_pure] <;> rfl
def n228 : Prim := .pair n225 n227
theorem n228_pure : n228.noAsk=true := by simp only [n228,Prim.noAsk,n225_pure,n227_pure] <;> rfl
def n229 : Prim := .comp n17 n228
theorem n229_pure : n229.noAsk=true := by simp only [n229,Prim.noAsk,n17_pure,n228_pure] <;> rfl
def n230 : Prim := .comp n14 n229
theorem n230_pure : n230.noAsk=true := by simp only [n230,Prim.noAsk,n14_pure,n229_pure] <;> rfl
def n231 : Prim := .comp n4 n216
def n232 : Prim := .pair n46 n6
theorem n232_pure : n232.noAsk=true := by simp only [n232,Prim.noAsk,n46_pure,n6_pure] <;> rfl
def n233 : Prim := .comp n19 n232
theorem n233_pure : n233.noAsk=true := by simp only [n233,Prim.noAsk,n19_pure,n232_pure] <;> rfl
def n234 : Prim := .pair n6 n46
theorem n234_pure : n234.noAsk=true := by simp only [n234,Prim.noAsk,n6_pure,n46_pure] <;> rfl
def n235 : Prim := .comp n19 n234
theorem n235_pure : n235.noAsk=true := by simp only [n235,Prim.noAsk,n19_pure,n234_pure] <;> rfl
def n236 : Prim := .pair n233 n235
theorem n236_pure : n236.noAsk=true := by simp only [n236,Prim.noAsk,n233_pure,n235_pure] <;> rfl
def n237 : Prim := .comp n17 n236
theorem n237_pure : n237.noAsk=true := by simp only [n237,Prim.noAsk,n17_pure,n236_pure] <;> rfl
def n238 : Prim := .comp n14 n237
theorem n238_pure : n238.noAsk=true := by simp only [n238,Prim.noAsk,n14_pure,n237_pure] <;> rfl
def n239 : Prim := .comp n35 n216
theorem n239_pure : n239.noAsk=true := by simp only [n239,Prim.noAsk,n35_pure,n216_pure] <;> rfl
def n240 : Prim := .comp n4 n239
def n241 : Prim := .comp n33 n216
theorem n241_pure : n241.noAsk=true := by simp only [n241,Prim.noAsk,n33_pure,n216_pure] <;> rfl
def n242 : Prim := .pair n241 n0
theorem n242_pure : n242.noAsk=true := by simp only [n242,Prim.noAsk,n241_pure,n0_pure] <;> rfl
def n243 : Prim := .comp n19 n242
theorem n243_pure : n243.noAsk=true := by simp only [n243,Prim.noAsk,n19_pure,n242_pure] <;> rfl
def n244 : Prim := .pair n0 n241
theorem n244_pure : n244.noAsk=true := by simp only [n244,Prim.noAsk,n0_pure,n241_pure] <;> rfl
def n245 : Prim := .comp n19 n244
theorem n245_pure : n245.noAsk=true := by simp only [n245,Prim.noAsk,n19_pure,n244_pure] <;> rfl
def n246 : Prim := .pair n243 n245
theorem n246_pure : n246.noAsk=true := by simp only [n246,Prim.noAsk,n243_pure,n245_pure] <;> rfl
def n247 : Prim := .comp n17 n246
theorem n247_pure : n247.noAsk=true := by simp only [n247,Prim.noAsk,n17_pure,n246_pure] <;> rfl
def n248 : Prim := .comp n14 n247
theorem n248_pure : n248.noAsk=true := by simp only [n248,Prim.noAsk,n14_pure,n247_pure] <;> rfl
def n249 : Prim := .comp n32 n216
theorem n249_pure : n249.noAsk=true := by simp only [n249,Prim.noAsk,n32_pure,n216_pure] <;> rfl
def n250 : Prim := .comp n4 n249
def n251 : Prim := .pair n192 n249
theorem n251_pure : n251.noAsk=true := by simp only [n251,Prim.noAsk,n192_pure,n249_pure] <;> rfl
def n252 : Prim := .comp n41 n251
theorem n252_pure : n252.noAsk=true := by simp only [n252,Prim.noAsk,n41_pure,n251_pure] <;> rfl
def n253 : Prim := .comp n250 n2
def n254 : Prim := .prec n0 n253
def n255 : Prim := .comp n12 n248
theorem n255_pure : n255.noAsk=true := by simp only [n255,Prim.noAsk,n12_pure,n248_pure] <;> rfl
def n256 : Prim := .pair n5 n255
theorem n256_pure : n256.noAsk=true := by simp only [n256,Prim.noAsk,n5_pure,n255_pure] <;> rfl
def n257 : Prim := .comp n254 n256
def n258 : Prim := .comp n14 n248
theorem n258_pure : n258.noAsk=true := by simp only [n258,Prim.noAsk,n14_pure,n248_pure] <;> rfl
def n259 : Prim := .comp n252 n2
theorem n259_pure : n259.noAsk=true := by simp only [n259,Prim.noAsk,n252_pure,n2_pure] <;> rfl
def n260 : Prim := .prec n0 n259
theorem n260_pure : n260.noAsk=true := by simp only [n260,Prim.noAsk,n0_pure,n259_pure] <;> rfl
def n261 : Prim := .comp n12 n258
theorem n261_pure : n261.noAsk=true := by simp only [n261,Prim.noAsk,n12_pure,n258_pure] <;> rfl
def n262 : Prim := .pair n5 n261
theorem n262_pure : n262.noAsk=true := by simp only [n262,Prim.noAsk,n5_pure,n261_pure] <;> rfl
def n263 : Prim := .comp n260 n262
theorem n263_pure : n263.noAsk=true := by simp only [n263,Prim.noAsk,n260_pure,n262_pure] <;> rfl
def n264 : Prim := .pair n257 n263
def n265 : Prim := .comp n17 n264
def n266 : Prim := .comp n240 n2
def n267 : Prim := .prec n0 n266
def n268 : Prim := .comp n12 n238
theorem n268_pure : n268.noAsk=true := by simp only [n268,Prim.noAsk,n12_pure,n238_pure] <;> rfl
def n269 : Prim := .pair n5 n268
theorem n269_pure : n269.noAsk=true := by simp only [n269,Prim.noAsk,n5_pure,n268_pure] <;> rfl
def n270 : Prim := .comp n267 n269
def n271 : Prim := .comp n14 n238
theorem n271_pure : n271.noAsk=true := by simp only [n271,Prim.noAsk,n14_pure,n238_pure] <;> rfl
def n272 : Prim := .comp n265 n2
def n273 : Prim := .prec n0 n272
def n274 : Prim := .comp n12 n271
theorem n274_pure : n274.noAsk=true := by simp only [n274,Prim.noAsk,n12_pure,n271_pure] <;> rfl
def n275 : Prim := .pair n5 n274
theorem n275_pure : n275.noAsk=true := by simp only [n275,Prim.noAsk,n5_pure,n274_pure] <;> rfl
def n276 : Prim := .comp n273 n275
def n277 : Prim := .pair n270 n276
def n278 : Prim := .comp n17 n277
def n279 : Prim := .comp n231 n2
def n280 : Prim := .prec n0 n279
def n281 : Prim := .comp n12 n230
theorem n281_pure : n281.noAsk=true := by simp only [n281,Prim.noAsk,n12_pure,n230_pure] <;> rfl
def n282 : Prim := .pair n5 n281
theorem n282_pure : n282.noAsk=true := by simp only [n282,Prim.noAsk,n5_pure,n281_pure] <;> rfl
def n283 : Prim := .comp n280 n282
def n284 : Prim := .comp n14 n230
theorem n284_pure : n284.noAsk=true := by simp only [n284,Prim.noAsk,n14_pure,n230_pure] <;> rfl
def n285 : Prim := .comp n278 n2
def n286 : Prim := .prec n0 n285
def n287 : Prim := .comp n12 n284
theorem n287_pure : n287.noAsk=true := by simp only [n287,Prim.noAsk,n12_pure,n284_pure] <;> rfl
def n288 : Prim := .pair n5 n287
theorem n288_pure : n288.noAsk=true := by simp only [n288,Prim.noAsk,n5_pure,n287_pure] <;> rfl
def n289 : Prim := .comp n286 n288
def n290 : Prim := .pair n283 n289
def n291 : Prim := .comp n17 n290
def n292 : Prim := .pair n0 n218
theorem n292_pure : n292.noAsk=true := by simp only [n292,Prim.noAsk,n0_pure,n218_pure] <;> rfl
def n293 : Prim := .pair n0 n292
theorem n293_pure : n293.noAsk=true := by simp only [n293,Prim.noAsk,n0_pure,n292_pure] <;> rfl
def n294 : Prim := .pair n6 n293
theorem n294_pure : n294.noAsk=true := by simp only [n294,Prim.noAsk,n6_pure,n293_pure] <;> rfl
def n295 : Prim := .comp n1 n216
theorem n295_pure : n295.noAsk=true := by simp only [n295,Prim.noAsk,n1_pure,n216_pure] <;> rfl
def n296 : Prim := .pair n295 n292
theorem n296_pure : n296.noAsk=true := by simp only [n296,Prim.noAsk,n295_pure,n292_pure] <;> rfl
def n297 : Prim := .pair n6 n296
theorem n297_pure : n297.noAsk=true := by simp only [n297,Prim.noAsk,n6_pure,n296_pure] <;> rfl
def n298 : Prim := .comp n2 n216
theorem n298_pure : n298.noAsk=true := by simp only [n298,Prim.noAsk,n2_pure,n216_pure] <;> rfl
def n299 : Prim := .pair n298 n292
theorem n299_pure : n299.noAsk=true := by simp only [n299,Prim.noAsk,n298_pure,n292_pure] <;> rfl
def n300 : Prim := .pair n6 n299
theorem n300_pure : n300.noAsk=true := by simp only [n300,Prim.noAsk,n6_pure,n299_pure] <;> rfl
def n301 : Prim := .comp n3 n216
theorem n301_pure : n301.noAsk=true := by simp only [n301,Prim.noAsk,n3_pure,n216_pure] <;> rfl
def n302 : Prim := .pair n301 n292
theorem n302_pure : n302.noAsk=true := by simp only [n302,Prim.noAsk,n301_pure,n292_pure] <;> rfl
def n303 : Prim := .pair n6 n302
theorem n303_pure : n303.noAsk=true := by simp only [n303,Prim.noAsk,n6_pure,n302_pure] <;> rfl
def n304 : Prim := .pair n291 n292
def n305 : Prim := .pair n6 n304
def n306 : Prim := .pair n223 n216
theorem n306_pure : n306.noAsk=true := by simp only [n306,Prim.noAsk,n223_pure,n216_pure] <;> rfl
def n307 : Prim := .pair n0 n306
theorem n307_pure : n307.noAsk=true := by simp only [n307,Prim.noAsk,n0_pure,n306_pure] <;> rfl
def n308 : Prim := .pair n307 n218
theorem n308_pure : n308.noAsk=true := by simp only [n308,Prim.noAsk,n307_pure,n218_pure] <;> rfl
def n309 : Prim := .comp n1 n308
theorem n309_pure : n309.noAsk=true := by simp only [n309,Prim.noAsk,n1_pure,n308_pure] <;> rfl
def n310 : Prim := .pair n216 n309
theorem n310_pure : n310.noAsk=true := by simp only [n310,Prim.noAsk,n216_pure,n309_pure] <;> rfl
def n311 : Prim := .pair n222 n310
theorem n311_pure : n311.noAsk=true := by simp only [n311,Prim.noAsk,n222_pure,n310_pure] <;> rfl
def n312 : Prim := .pair n0 n311
theorem n312_pure : n312.noAsk=true := by simp only [n312,Prim.noAsk,n0_pure,n311_pure] <;> rfl
def n313 : Prim := .pair n94 n222
theorem n313_pure : n313.noAsk=true := by simp only [n313,Prim.noAsk,n94_pure,n222_pure] <;> rfl
def n314 : Prim := .pair n313 n218
theorem n314_pure : n314.noAsk=true := by simp only [n314,Prim.noAsk,n313_pure,n218_pure] <;> rfl
def n315 : Prim := .comp n1 n314
theorem n315_pure : n315.noAsk=true := by simp only [n315,Prim.noAsk,n1_pure,n314_pure] <;> rfl
def n316 : Prim := .pair n216 n315
theorem n316_pure : n316.noAsk=true := by simp only [n316,Prim.noAsk,n216_pure,n315_pure] <;> rfl
def n317 : Prim := .pair n223 n316
theorem n317_pure : n317.noAsk=true := by simp only [n317,Prim.noAsk,n223_pure,n316_pure] <;> rfl
def n318 : Prim := .pair n0 n317
theorem n318_pure : n318.noAsk=true := by simp only [n318,Prim.noAsk,n0_pure,n317_pure] <;> rfl
def n319 : Prim := .pair n301 n0
theorem n319_pure : n319.noAsk=true := by simp only [n319,Prim.noAsk,n301_pure,n0_pure] <;> rfl
def n320 : Prim := .pair n298 n319
theorem n320_pure : n320.noAsk=true := by simp only [n320,Prim.noAsk,n298_pure,n319_pure] <;> rfl
def n321 : Prim := .pair n223 n320
theorem n321_pure : n321.noAsk=true := by simp only [n321,Prim.noAsk,n223_pure,n320_pure] <;> rfl
def n322 : Prim := .pair n6 n6
theorem n322_pure : n322.noAsk=true := by simp only [n322,Prim.noAsk,n6_pure,n6_pure] <;> rfl
def n323 : Prim := .pair n322 n321
theorem n323_pure : n323.noAsk=true := by simp only [n323,Prim.noAsk,n322_pure,n321_pure] <;> rfl
def n324 : Prim := .pair n323 n218
theorem n324_pure : n324.noAsk=true := by simp only [n324,Prim.noAsk,n323_pure,n218_pure] <;> rfl
def n325 : Prim := .comp n1 n324
theorem n325_pure : n325.noAsk=true := by simp only [n325,Prim.noAsk,n1_pure,n324_pure] <;> rfl
def n326 : Prim := .pair n298 n325
theorem n326_pure : n326.noAsk=true := by simp only [n326,Prim.noAsk,n298_pure,n325_pure] <;> rfl
def n327 : Prim := .pair n222 n326
theorem n327_pure : n327.noAsk=true := by simp only [n327,Prim.noAsk,n222_pure,n326_pure] <;> rfl
def n328 : Prim := .pair n0 n327
theorem n328_pure : n328.noAsk=true := by simp only [n328,Prim.noAsk,n0_pure,n327_pure] <;> rfl
def n329 : Prim := .pair n216 n0
theorem n329_pure : n329.noAsk=true := by simp only [n329,Prim.noAsk,n216_pure,n0_pure] <;> rfl
def n330 : Prim := .pair n221 n329
theorem n330_pure : n330.noAsk=true := by simp only [n330,Prim.noAsk,n221_pure,n329_pure] <;> rfl
def n331 : Prim := .pair n95 n330
theorem n331_pure : n331.noAsk=true := by simp only [n331,Prim.noAsk,n95_pure,n330_pure] <;> rfl
def n332 : Prim := .pair n331 n218
theorem n332_pure : n332.noAsk=true := by simp only [n332,Prim.noAsk,n331_pure,n218_pure] <;> rfl
def n333 : Prim := .comp n1 n332
theorem n333_pure : n333.noAsk=true := by simp only [n333,Prim.noAsk,n1_pure,n332_pure] <;> rfl
def n334 : Prim := .pair n329 n333
theorem n334_pure : n334.noAsk=true := by simp only [n334,Prim.noAsk,n329_pure,n333_pure] <;> rfl
def n335 : Prim := .pair n221 n334
theorem n335_pure : n335.noAsk=true := by simp only [n335,Prim.noAsk,n221_pure,n334_pure] <;> rfl
def n336 : Prim := .pair n0 n335
theorem n336_pure : n336.noAsk=true := by simp only [n336,Prim.noAsk,n0_pure,n335_pure] <;> rfl
def n337 : Prim := .pair n0 n25
theorem n337_pure : n337.noAsk=true := by simp only [n337,Prim.noAsk,n0_pure,n25_pure] <;> rfl
def n338 : Prim := .pair n322 n337
theorem n338_pure : n338.noAsk=true := by simp only [n338,Prim.noAsk,n322_pure,n337_pure] <;> rfl
def n339 : Prim := .pair n220 n123
theorem n339_pure : n339.noAsk=true := by simp only [n339,Prim.noAsk,n220_pure,n123_pure] <;> rfl
def n340 : Prim := .comp n19 n339
theorem n340_pure : n340.noAsk=true := by simp only [n340,Prim.noAsk,n19_pure,n339_pure] <;> rfl
def n341 : Prim := .pair n123 n220
theorem n341_pure : n341.noAsk=true := by simp only [n341,Prim.noAsk,n123_pure,n220_pure] <;> rfl
def n342 : Prim := .comp n19 n341
theorem n342_pure : n342.noAsk=true := by simp only [n342,Prim.noAsk,n19_pure,n341_pure] <;> rfl
def n343 : Prim := .pair n340 n342
theorem n343_pure : n343.noAsk=true := by simp only [n343,Prim.noAsk,n340_pure,n342_pure] <;> rfl
def n344 : Prim := .comp n17 n343
theorem n344_pure : n344.noAsk=true := by simp only [n344,Prim.noAsk,n17_pure,n343_pure] <;> rfl
def n345 : Prim := .comp n14 n344
theorem n345_pure : n345.noAsk=true := by simp only [n345,Prim.noAsk,n14_pure,n344_pure] <;> rfl
def n346 : Prim := .comp n336 n2
theorem n346_pure : n346.noAsk=true := by simp only [n346,Prim.noAsk,n336_pure,n2_pure] <;> rfl
def n347 : Prim := .prec n0 n346
theorem n347_pure : n347.noAsk=true := by simp only [n347,Prim.noAsk,n0_pure,n346_pure] <;> rfl
def n348 : Prim := .comp n12 n345
theorem n348_pure : n348.noAsk=true := by simp only [n348,Prim.noAsk,n12_pure,n345_pure] <;> rfl
def n349 : Prim := .pair n5 n348
theorem n349_pure : n349.noAsk=true := by simp only [n349,Prim.noAsk,n5_pure,n348_pure] <;> rfl
def n350 : Prim := .comp n347 n349
theorem n350_pure : n350.noAsk=true := by simp only [n350,Prim.noAsk,n347_pure,n349_pure] <;> rfl
def n351 : Prim := .comp n14 n345
theorem n351_pure : n351.noAsk=true := by simp only [n351,Prim.noAsk,n14_pure,n345_pure] <;> rfl
def n352 : Prim := .comp n338 n2
theorem n352_pure : n352.noAsk=true := by simp only [n352,Prim.noAsk,n338_pure,n2_pure] <;> rfl
def n353 : Prim := .prec n0 n352
theorem n353_pure : n353.noAsk=true := by simp only [n353,Prim.noAsk,n0_pure,n352_pure] <;> rfl
def n354 : Prim := .comp n12 n351
theorem n354_pure : n354.noAsk=true := by simp only [n354,Prim.noAsk,n12_pure,n351_pure] <;> rfl
def n355 : Prim := .pair n5 n354
theorem n355_pure : n355.noAsk=true := by simp only [n355,Prim.noAsk,n5_pure,n354_pure] <;> rfl
def n356 : Prim := .comp n353 n355
theorem n356_pure : n356.noAsk=true := by simp only [n356,Prim.noAsk,n353_pure,n355_pure] <;> rfl
def n357 : Prim := .pair n350 n356
theorem n357_pure : n357.noAsk=true := by simp only [n357,Prim.noAsk,n350_pure,n356_pure] <;> rfl
def n358 : Prim := .comp n17 n357
theorem n358_pure : n358.noAsk=true := by simp only [n358,Prim.noAsk,n17_pure,n357_pure] <;> rfl
def n359 : Prim := .pair n220 n114
theorem n359_pure : n359.noAsk=true := by simp only [n359,Prim.noAsk,n220_pure,n114_pure] <;> rfl
def n360 : Prim := .comp n19 n359
theorem n360_pure : n360.noAsk=true := by simp only [n360,Prim.noAsk,n19_pure,n359_pure] <;> rfl
def n361 : Prim := .pair n114 n220
theorem n361_pure : n361.noAsk=true := by simp only [n361,Prim.noAsk,n114_pure,n220_pure] <;> rfl
def n362 : Prim := .comp n19 n361
theorem n362_pure : n362.noAsk=true := by simp only [n362,Prim.noAsk,n19_pure,n361_pure] <;> rfl
def n363 : Prim := .pair n360 n362
theorem n363_pure : n363.noAsk=true := by simp only [n363,Prim.noAsk,n360_pure,n362_pure] <;> rfl
def n364 : Prim := .comp n17 n363
theorem n364_pure : n364.noAsk=true := by simp only [n364,Prim.noAsk,n17_pure,n363_pure] <;> rfl
def n365 : Prim := .comp n14 n364
theorem n365_pure : n365.noAsk=true := by simp only [n365,Prim.noAsk,n14_pure,n364_pure] <;> rfl
def n366 : Prim := .comp n328 n2
theorem n366_pure : n366.noAsk=true := by simp only [n366,Prim.noAsk,n328_pure,n2_pure] <;> rfl
def n367 : Prim := .prec n0 n366
theorem n367_pure : n367.noAsk=true := by simp only [n367,Prim.noAsk,n0_pure,n366_pure] <;> rfl
def n368 : Prim := .comp n12 n365
theorem n368_pure : n368.noAsk=true := by simp only [n368,Prim.noAsk,n12_pure,n365_pure] <;> rfl
def n369 : Prim := .pair n5 n368
theorem n369_pure : n369.noAsk=true := by simp only [n369,Prim.noAsk,n5_pure,n368_pure] <;> rfl
def n370 : Prim := .comp n367 n369
theorem n370_pure : n370.noAsk=true := by simp only [n370,Prim.noAsk,n367_pure,n369_pure] <;> rfl
def n371 : Prim := .comp n14 n365
theorem n371_pure : n371.noAsk=true := by simp only [n371,Prim.noAsk,n14_pure,n365_pure] <;> rfl
def n372 : Prim := .comp n358 n2
theorem n372_pure : n372.noAsk=true := by simp only [n372,Prim.noAsk,n358_pure,n2_pure] <;> rfl
def n373 : Prim := .prec n0 n372
theorem n373_pure : n373.noAsk=true := by simp only [n373,Prim.noAsk,n0_pure,n372_pure] <;> rfl
def n374 : Prim := .comp n12 n371
theorem n374_pure : n374.noAsk=true := by simp only [n374,Prim.noAsk,n12_pure,n371_pure] <;> rfl
def n375 : Prim := .pair n5 n374
theorem n375_pure : n375.noAsk=true := by simp only [n375,Prim.noAsk,n5_pure,n374_pure] <;> rfl
def n376 : Prim := .comp n373 n375
theorem n376_pure : n376.noAsk=true := by simp only [n376,Prim.noAsk,n373_pure,n375_pure] <;> rfl
def n377 : Prim := .pair n370 n376
theorem n377_pure : n377.noAsk=true := by simp only [n377,Prim.noAsk,n370_pure,n376_pure] <;> rfl
def n378 : Prim := .comp n17 n377
theorem n378_pure : n378.noAsk=true := by simp only [n378,Prim.noAsk,n17_pure,n377_pure] <;> rfl
def n379 : Prim := .pair n94 n0
theorem n379_pure : n379.noAsk=true := by simp only [n379,Prim.noAsk,n94_pure,n0_pure] <;> rfl
def n380 : Prim := .pair n220 n379
theorem n380_pure : n380.noAsk=true := by simp only [n380,Prim.noAsk,n220_pure,n379_pure] <;> rfl
def n381 : Prim := .comp n19 n380
theorem n381_pure : n381.noAsk=true := by simp only [n381,Prim.noAsk,n19_pure,n380_pure] <;> rfl
def n382 : Prim := .pair n379 n220
theorem n382_pure : n382.noAsk=true := by simp only [n382,Prim.noAsk,n379_pure,n220_pure] <;> rfl
def n383 : Prim := .comp n19 n382
theorem n383_pure : n383.noAsk=true := by simp only [n383,Prim.noAsk,n19_pure,n382_pure] <;> rfl
def n384 : Prim := .pair n381 n383
theorem n384_pure : n384.noAsk=true := by simp only [n384,Prim.noAsk,n381_pure,n383_pure] <;> rfl
def n385 : Prim := .comp n17 n384
theorem n385_pure : n385.noAsk=true := by simp only [n385,Prim.noAsk,n17_pure,n384_pure] <;> rfl
def n386 : Prim := .comp n14 n385
theorem n386_pure : n386.noAsk=true := by simp only [n386,Prim.noAsk,n14_pure,n385_pure] <;> rfl
def n387 : Prim := .comp n318 n2
theorem n387_pure : n387.noAsk=true := by simp only [n387,Prim.noAsk,n318_pure,n2_pure] <;> rfl
def n388 : Prim := .prec n0 n387
theorem n388_pure : n388.noAsk=true := by simp only [n388,Prim.noAsk,n0_pure,n387_pure] <;> rfl
def n389 : Prim := .comp n12 n386
theorem n389_pure : n389.noAsk=true := by simp only [n389,Prim.noAsk,n12_pure,n386_pure] <;> rfl
def n390 : Prim := .pair n5 n389
theorem n390_pure : n390.noAsk=true := by simp only [n390,Prim.noAsk,n5_pure,n389_pure] <;> rfl
def n391 : Prim := .comp n388 n390
theorem n391_pure : n391.noAsk=true := by simp only [n391,Prim.noAsk,n388_pure,n390_pure] <;> rfl
def n392 : Prim := .comp n14 n386
theorem n392_pure : n392.noAsk=true := by simp only [n392,Prim.noAsk,n14_pure,n386_pure] <;> rfl
def n393 : Prim := .comp n378 n2
theorem n393_pure : n393.noAsk=true := by simp only [n393,Prim.noAsk,n378_pure,n2_pure] <;> rfl
def n394 : Prim := .prec n0 n393
theorem n394_pure : n394.noAsk=true := by simp only [n394,Prim.noAsk,n0_pure,n393_pure] <;> rfl
def n395 : Prim := .comp n12 n392
theorem n395_pure : n395.noAsk=true := by simp only [n395,Prim.noAsk,n12_pure,n392_pure] <;> rfl
def n396 : Prim := .pair n5 n395
theorem n396_pure : n396.noAsk=true := by simp only [n396,Prim.noAsk,n5_pure,n395_pure] <;> rfl
def n397 : Prim := .comp n394 n396
theorem n397_pure : n397.noAsk=true := by simp only [n397,Prim.noAsk,n394_pure,n396_pure] <;> rfl
def n398 : Prim := .pair n391 n397
theorem n398_pure : n398.noAsk=true := by simp only [n398,Prim.noAsk,n391_pure,n397_pure] <;> rfl
def n399 : Prim := .comp n17 n398
theorem n399_pure : n399.noAsk=true := by simp only [n399,Prim.noAsk,n17_pure,n398_pure] <;> rfl
def n400 : Prim := .pair n220 n110
theorem n400_pure : n400.noAsk=true := by simp only [n400,Prim.noAsk,n220_pure,n110_pure] <;> rfl
def n401 : Prim := .comp n19 n400
theorem n401_pure : n401.noAsk=true := by simp only [n401,Prim.noAsk,n19_pure,n400_pure] <;> rfl
def n402 : Prim := .pair n110 n220
theorem n402_pure : n402.noAsk=true := by simp only [n402,Prim.noAsk,n110_pure,n220_pure] <;> rfl
def n403 : Prim := .comp n19 n402
theorem n403_pure : n403.noAsk=true := by simp only [n403,Prim.noAsk,n19_pure,n402_pure] <;> rfl
def n404 : Prim := .pair n401 n403
theorem n404_pure : n404.noAsk=true := by simp only [n404,Prim.noAsk,n401_pure,n403_pure] <;> rfl
def n405 : Prim := .comp n17 n404
theorem n405_pure : n405.noAsk=true := by simp only [n405,Prim.noAsk,n17_pure,n404_pure] <;> rfl
def n406 : Prim := .comp n14 n405
theorem n406_pure : n406.noAsk=true := by simp only [n406,Prim.noAsk,n14_pure,n405_pure] <;> rfl
def n407 : Prim := .comp n312 n2
theorem n407_pure : n407.noAsk=true := by simp only [n407,Prim.noAsk,n312_pure,n2_pure] <;> rfl
def n408 : Prim := .prec n0 n407
theorem n408_pure : n408.noAsk=true := by simp only [n408,Prim.noAsk,n0_pure,n407_pure] <;> rfl
def n409 : Prim := .comp n12 n406
theorem n409_pure : n409.noAsk=true := by simp only [n409,Prim.noAsk,n12_pure,n406_pure] <;> rfl
def n410 : Prim := .pair n5 n409
theorem n410_pure : n410.noAsk=true := by simp only [n410,Prim.noAsk,n5_pure,n409_pure] <;> rfl
def n411 : Prim := .comp n408 n410
theorem n411_pure : n411.noAsk=true := by simp only [n411,Prim.noAsk,n408_pure,n410_pure] <;> rfl
def n412 : Prim := .comp n14 n406
theorem n412_pure : n412.noAsk=true := by simp only [n412,Prim.noAsk,n14_pure,n406_pure] <;> rfl
def n413 : Prim := .comp n399 n2
theorem n413_pure : n413.noAsk=true := by simp only [n413,Prim.noAsk,n399_pure,n2_pure] <;> rfl
def n414 : Prim := .prec n0 n413
theorem n414_pure : n414.noAsk=true := by simp only [n414,Prim.noAsk,n0_pure,n413_pure] <;> rfl
def n415 : Prim := .comp n12 n412
theorem n415_pure : n415.noAsk=true := by simp only [n415,Prim.noAsk,n12_pure,n412_pure] <;> rfl
def n416 : Prim := .pair n5 n415
theorem n416_pure : n416.noAsk=true := by simp only [n416,Prim.noAsk,n5_pure,n415_pure] <;> rfl
def n417 : Prim := .comp n414 n416
theorem n417_pure : n417.noAsk=true := by simp only [n417,Prim.noAsk,n414_pure,n416_pure] <;> rfl
def n418 : Prim := .pair n411 n417
theorem n418_pure : n418.noAsk=true := by simp only [n418,Prim.noAsk,n411_pure,n417_pure] <;> rfl
def n419 : Prim := .comp n17 n418
theorem n419_pure : n419.noAsk=true := by simp only [n419,Prim.noAsk,n17_pure,n418_pure] <;> rfl
def n420 : Prim := .pair n220 n95
theorem n420_pure : n420.noAsk=true := by simp only [n420,Prim.noAsk,n220_pure,n95_pure] <;> rfl
def n421 : Prim := .comp n19 n420
theorem n421_pure : n421.noAsk=true := by simp only [n421,Prim.noAsk,n19_pure,n420_pure] <;> rfl
def n422 : Prim := .pair n95 n220
theorem n422_pure : n422.noAsk=true := by simp only [n422,Prim.noAsk,n95_pure,n220_pure] <;> rfl
def n423 : Prim := .comp n19 n422
theorem n423_pure : n423.noAsk=true := by simp only [n423,Prim.noAsk,n19_pure,n422_pure] <;> rfl
def n424 : Prim := .pair n421 n423
theorem n424_pure : n424.noAsk=true := by simp only [n424,Prim.noAsk,n421_pure,n423_pure] <;> rfl
def n425 : Prim := .comp n17 n424
theorem n425_pure : n425.noAsk=true := by simp only [n425,Prim.noAsk,n17_pure,n424_pure] <;> rfl
def n426 : Prim := .comp n14 n425
theorem n426_pure : n426.noAsk=true := by simp only [n426,Prim.noAsk,n14_pure,n425_pure] <;> rfl
def n427 : Prim := .comp n305 n2
def n428 : Prim := .prec n0 n427
def n429 : Prim := .comp n12 n426
theorem n429_pure : n429.noAsk=true := by simp only [n429,Prim.noAsk,n12_pure,n426_pure] <;> rfl
def n430 : Prim := .pair n5 n429
theorem n430_pure : n430.noAsk=true := by simp only [n430,Prim.noAsk,n5_pure,n429_pure] <;> rfl
def n431 : Prim := .comp n428 n430
def n432 : Prim := .comp n14 n426
theorem n432_pure : n432.noAsk=true := by simp only [n432,Prim.noAsk,n14_pure,n426_pure] <;> rfl
def n433 : Prim := .comp n419 n2
theorem n433_pure : n433.noAsk=true := by simp only [n433,Prim.noAsk,n419_pure,n2_pure] <;> rfl
def n434 : Prim := .prec n0 n433
theorem n434_pure : n434.noAsk=true := by simp only [n434,Prim.noAsk,n0_pure,n433_pure] <;> rfl
def n435 : Prim := .comp n12 n432
theorem n435_pure : n435.noAsk=true := by simp only [n435,Prim.noAsk,n12_pure,n432_pure] <;> rfl
def n436 : Prim := .pair n5 n435
theorem n436_pure : n436.noAsk=true := by simp only [n436,Prim.noAsk,n5_pure,n435_pure] <;> rfl
def n437 : Prim := .comp n434 n436
theorem n437_pure : n437.noAsk=true := by simp only [n437,Prim.noAsk,n434_pure,n436_pure] <;> rfl
def n438 : Prim := .pair n431 n437
def n439 : Prim := .comp n17 n438
def n440 : Prim := .pair n220 n322
theorem n440_pure : n440.noAsk=true := by simp only [n440,Prim.noAsk,n220_pure,n322_pure] <;> rfl
def n441 : Prim := .comp n19 n440
theorem n441_pure : n441.noAsk=true := by simp only [n441,Prim.noAsk,n19_pure,n440_pure] <;> rfl
def n442 : Prim := .pair n322 n220
theorem n442_pure : n442.noAsk=true := by simp only [n442,Prim.noAsk,n322_pure,n220_pure] <;> rfl
def n443 : Prim := .comp n19 n442
theorem n443_pure : n443.noAsk=true := by simp only [n443,Prim.noAsk,n19_pure,n442_pure] <;> rfl
def n444 : Prim := .pair n441 n443
theorem n444_pure : n444.noAsk=true := by simp only [n444,Prim.noAsk,n441_pure,n443_pure] <;> rfl
def n445 : Prim := .comp n17 n444
theorem n445_pure : n445.noAsk=true := by simp only [n445,Prim.noAsk,n17_pure,n444_pure] <;> rfl
def n446 : Prim := .comp n14 n445
theorem n446_pure : n446.noAsk=true := by simp only [n446,Prim.noAsk,n14_pure,n445_pure] <;> rfl
def n447 : Prim := .comp n303 n2
theorem n447_pure : n447.noAsk=true := by simp only [n447,Prim.noAsk,n303_pure,n2_pure] <;> rfl
def n448 : Prim := .prec n0 n447
theorem n448_pure : n448.noAsk=true := by simp only [n448,Prim.noAsk,n0_pure,n447_pure] <;> rfl
def n449 : Prim := .comp n12 n446
theorem n449_pure : n449.noAsk=true := by simp only [n449,Prim.noAsk,n12_pure,n446_pure] <;> rfl
def n450 : Prim := .pair n5 n449
theorem n450_pure : n450.noAsk=true := by simp only [n450,Prim.noAsk,n5_pure,n449_pure] <;> rfl
def n451 : Prim := .comp n448 n450
theorem n451_pure : n451.noAsk=true := by simp only [n451,Prim.noAsk,n448_pure,n450_pure] <;> rfl
def n452 : Prim := .comp n14 n446
theorem n452_pure : n452.noAsk=true := by simp only [n452,Prim.noAsk,n14_pure,n446_pure] <;> rfl
def n453 : Prim := .comp n439 n2
def n454 : Prim := .prec n0 n453
def n455 : Prim := .comp n12 n452
theorem n455_pure : n455.noAsk=true := by simp only [n455,Prim.noAsk,n12_pure,n452_pure] <;> rfl
def n456 : Prim := .pair n5 n455
theorem n456_pure : n456.noAsk=true := by simp only [n456,Prim.noAsk,n5_pure,n455_pure] <;> rfl
def n457 : Prim := .comp n454 n456
def n458 : Prim := .pair n451 n457
def n459 : Prim := .comp n17 n458
def n460 : Prim := .pair n220 n94
theorem n460_pure : n460.noAsk=true := by simp only [n460,Prim.noAsk,n220_pure,n94_pure] <;> rfl
def n461 : Prim := .comp n19 n460
theorem n461_pure : n461.noAsk=true := by simp only [n461,Prim.noAsk,n19_pure,n460_pure] <;> rfl
def n462 : Prim := .pair n94 n220
theorem n462_pure : n462.noAsk=true := by simp only [n462,Prim.noAsk,n94_pure,n220_pure] <;> rfl
def n463 : Prim := .comp n19 n462
theorem n463_pure : n463.noAsk=true := by simp only [n463,Prim.noAsk,n19_pure,n462_pure] <;> rfl
def n464 : Prim := .pair n461 n463
theorem n464_pure : n464.noAsk=true := by simp only [n464,Prim.noAsk,n461_pure,n463_pure] <;> rfl
def n465 : Prim := .comp n17 n464
theorem n465_pure : n465.noAsk=true := by simp only [n465,Prim.noAsk,n17_pure,n464_pure] <;> rfl
def n466 : Prim := .comp n14 n465
theorem n466_pure : n466.noAsk=true := by simp only [n466,Prim.noAsk,n14_pure,n465_pure] <;> rfl
def n467 : Prim := .comp n300 n2
theorem n467_pure : n467.noAsk=true := by simp only [n467,Prim.noAsk,n300_pure,n2_pure] <;> rfl
def n468 : Prim := .prec n0 n467
theorem n468_pure : n468.noAsk=true := by simp only [n468,Prim.noAsk,n0_pure,n467_pure] <;> rfl
def n469 : Prim := .comp n12 n466
theorem n469_pure : n469.noAsk=true := by simp only [n469,Prim.noAsk,n12_pure,n466_pure] <;> rfl
def n470 : Prim := .pair n5 n469
theorem n470_pure : n470.noAsk=true := by simp only [n470,Prim.noAsk,n5_pure,n469_pure] <;> rfl
def n471 : Prim := .comp n468 n470
theorem n471_pure : n471.noAsk=true := by simp only [n471,Prim.noAsk,n468_pure,n470_pure] <;> rfl
def n472 : Prim := .comp n14 n466
theorem n472_pure : n472.noAsk=true := by simp only [n472,Prim.noAsk,n14_pure,n466_pure] <;> rfl
def n473 : Prim := .comp n459 n2
def n474 : Prim := .prec n0 n473
def n475 : Prim := .comp n12 n472
theorem n475_pure : n475.noAsk=true := by simp only [n475,Prim.noAsk,n12_pure,n472_pure] <;> rfl
def n476 : Prim := .pair n5 n475
theorem n476_pure : n476.noAsk=true := by simp only [n476,Prim.noAsk,n5_pure,n475_pure] <;> rfl
def n477 : Prim := .comp n474 n476
def n478 : Prim := .pair n471 n477
def n479 : Prim := .comp n17 n478
def n480 : Prim := .pair n220 n6
theorem n480_pure : n480.noAsk=true := by simp only [n480,Prim.noAsk,n220_pure,n6_pure] <;> rfl
def n481 : Prim := .comp n19 n480
theorem n481_pure : n481.noAsk=true := by simp only [n481,Prim.noAsk,n19_pure,n480_pure] <;> rfl
def n482 : Prim := .pair n6 n220
theorem n482_pure : n482.noAsk=true := by simp only [n482,Prim.noAsk,n6_pure,n220_pure] <;> rfl
def n483 : Prim := .comp n19 n482
theorem n483_pure : n483.noAsk=true := by simp only [n483,Prim.noAsk,n19_pure,n482_pure] <;> rfl
def n484 : Prim := .pair n481 n483
theorem n484_pure : n484.noAsk=true := by simp only [n484,Prim.noAsk,n481_pure,n483_pure] <;> rfl
def n485 : Prim := .comp n17 n484
theorem n485_pure : n485.noAsk=true := by simp only [n485,Prim.noAsk,n17_pure,n484_pure] <;> rfl
def n486 : Prim := .comp n14 n485
theorem n486_pure : n486.noAsk=true := by simp only [n486,Prim.noAsk,n14_pure,n485_pure] <;> rfl
def n487 : Prim := .comp n297 n2
theorem n487_pure : n487.noAsk=true := by simp only [n487,Prim.noAsk,n297_pure,n2_pure] <;> rfl
def n488 : Prim := .prec n0 n487
theorem n488_pure : n488.noAsk=true := by simp only [n488,Prim.noAsk,n0_pure,n487_pure] <;> rfl
def n489 : Prim := .comp n12 n486
theorem n489_pure : n489.noAsk=true := by simp only [n489,Prim.noAsk,n12_pure,n486_pure] <;> rfl
def n490 : Prim := .pair n5 n489
theorem n490_pure : n490.noAsk=true := by simp only [n490,Prim.noAsk,n5_pure,n489_pure] <;> rfl
def n491 : Prim := .comp n488 n490
theorem n491_pure : n491.noAsk=true := by simp only [n491,Prim.noAsk,n488_pure,n490_pure] <;> rfl
def n492 : Prim := .comp n14 n486
theorem n492_pure : n492.noAsk=true := by simp only [n492,Prim.noAsk,n14_pure,n486_pure] <;> rfl
def n493 : Prim := .comp n479 n2
def n494 : Prim := .prec n0 n493
def n495 : Prim := .comp n12 n492
theorem n495_pure : n495.noAsk=true := by simp only [n495,Prim.noAsk,n12_pure,n492_pure] <;> rfl
def n496 : Prim := .pair n5 n495
theorem n496_pure : n496.noAsk=true := by simp only [n496,Prim.noAsk,n5_pure,n495_pure] <;> rfl
def n497 : Prim := .comp n494 n496
def n498 : Prim := .pair n491 n497
def n499 : Prim := .comp n17 n498
def n500 : Prim := .pair n220 n0
theorem n500_pure : n500.noAsk=true := by simp only [n500,Prim.noAsk,n220_pure,n0_pure] <;> rfl
def n501 : Prim := .comp n19 n500
theorem n501_pure : n501.noAsk=true := by simp only [n501,Prim.noAsk,n19_pure,n500_pure] <;> rfl
def n502 : Prim := .pair n0 n220
theorem n502_pure : n502.noAsk=true := by simp only [n502,Prim.noAsk,n0_pure,n220_pure] <;> rfl
def n503 : Prim := .comp n19 n502
theorem n503_pure : n503.noAsk=true := by simp only [n503,Prim.noAsk,n19_pure,n502_pure] <;> rfl
def n504 : Prim := .pair n501 n503
theorem n504_pure : n504.noAsk=true := by simp only [n504,Prim.noAsk,n501_pure,n503_pure] <;> rfl
def n505 : Prim := .comp n17 n504
theorem n505_pure : n505.noAsk=true := by simp only [n505,Prim.noAsk,n17_pure,n504_pure] <;> rfl
def n506 : Prim := .comp n14 n505
theorem n506_pure : n506.noAsk=true := by simp only [n506,Prim.noAsk,n14_pure,n505_pure] <;> rfl
def n507 : Prim := .comp n294 n2
theorem n507_pure : n507.noAsk=true := by simp only [n507,Prim.noAsk,n294_pure,n2_pure] <;> rfl
def n508 : Prim := .prec n0 n507
theorem n508_pure : n508.noAsk=true := by simp only [n508,Prim.noAsk,n0_pure,n507_pure] <;> rfl
def n509 : Prim := .comp n12 n506
theorem n509_pure : n509.noAsk=true := by simp only [n509,Prim.noAsk,n12_pure,n506_pure] <;> rfl
def n510 : Prim := .pair n5 n509
theorem n510_pure : n510.noAsk=true := by simp only [n510,Prim.noAsk,n5_pure,n509_pure] <;> rfl
def n511 : Prim := .comp n508 n510
theorem n511_pure : n511.noAsk=true := by simp only [n511,Prim.noAsk,n508_pure,n510_pure] <;> rfl
def n512 : Prim := .comp n14 n506
theorem n512_pure : n512.noAsk=true := by simp only [n512,Prim.noAsk,n14_pure,n506_pure] <;> rfl
def n513 : Prim := .comp n499 n2
def n514 : Prim := .prec n0 n513
def n515 : Prim := .comp n12 n512
theorem n515_pure : n515.noAsk=true := by simp only [n515,Prim.noAsk,n12_pure,n512_pure] <;> rfl
def n516 : Prim := .pair n5 n515
theorem n516_pure : n516.noAsk=true := by simp only [n516,Prim.noAsk,n5_pure,n515_pure] <;> rfl
def n517 : Prim := .comp n514 n516
def n518 : Prim := .pair n511 n517
def n519 : Prim := .comp n17 n518
def n520 : Prim := .comp n87 n218
theorem n520_pure : n520.noAsk=true := by simp only [n520,Prim.noAsk,n87_pure,n218_pure] <;> rfl
def n521 : Prim := .comp n2 n520
theorem n521_pure : n521.noAsk=true := by simp only [n521,Prim.noAsk,n2_pure,n520_pure] <;> rfl
def n522 : Prim := .comp n3 n520
theorem n522_pure : n522.noAsk=true := by simp only [n522,Prim.noAsk,n3_pure,n520_pure] <;> rfl
def n523 : Prim := .comp n88 n218
theorem n523_pure : n523.noAsk=true := by simp only [n523,Prim.noAsk,n88_pure,n218_pure] <;> rfl
def n524 : Prim := .comp n59 n522
theorem n524_pure : n524.noAsk=true := by simp only [n524,Prim.noAsk,n59_pure,n522_pure] <;> rfl
def n525 : Prim := .comp n61 n522
theorem n525_pure : n525.noAsk=true := by simp only [n525,Prim.noAsk,n61_pure,n522_pure] <;> rfl
def n526 : Prim := .comp n215 n522
theorem n526_pure : n526.noAsk=true := by simp only [n526,Prim.noAsk,n215_pure,n522_pure] <;> rfl
def n527 : Prim := .comp n217 n522
theorem n527_pure : n527.noAsk=true := by simp only [n527,Prim.noAsk,n217_pure,n522_pure] <;> rfl
def n528 : Prim := .comp n62 n522
theorem n528_pure : n528.noAsk=true := by simp only [n528,Prim.noAsk,n62_pure,n522_pure] <;> rfl
def n529 : Prim := .comp n2 n522
theorem n529_pure : n529.noAsk=true := by simp only [n529,Prim.noAsk,n2_pure,n522_pure] <;> rfl
def n530 : Prim := .comp n3 n522
theorem n530_pure : n530.noAsk=true := by simp only [n530,Prim.noAsk,n3_pure,n522_pure] <;> rfl
def n531 : Prim := .pair n6 n214
theorem n531_pure : n531.noAsk=true := by simp only [n531,Prim.noAsk,n6_pure,n214_pure] <;> rfl
def n532 : Prim := .pair n531 n523
theorem n532_pure : n532.noAsk=true := by simp only [n532,Prim.noAsk,n531_pure,n523_pure] <;> rfl
def n533 : Prim := .comp n1 n532
theorem n533_pure : n533.noAsk=true := by simp only [n533,Prim.noAsk,n1_pure,n532_pure] <;> rfl
def n534 : Prim := .pair n530 n533
theorem n534_pure : n534.noAsk=true := by simp only [n534,Prim.noAsk,n530_pure,n533_pure] <;> rfl
def n535 : Prim := .pair n529 n534
theorem n535_pure : n535.noAsk=true := by simp only [n535,Prim.noAsk,n529_pure,n534_pure] <;> rfl
def n536 : Prim := .pair n0 n535
theorem n536_pure : n536.noAsk=true := by simp only [n536,Prim.noAsk,n0_pure,n535_pure] <;> rfl
def n537 : Prim := .pair n522 n214
theorem n537_pure : n537.noAsk=true := by simp only [n537,Prim.noAsk,n522_pure,n214_pure] <;> rfl
def n538 : Prim := .pair n0 n523
theorem n538_pure : n538.noAsk=true := by simp only [n538,Prim.noAsk,n0_pure,n523_pure] <;> rfl
def n539 : Prim := .pair n537 n538
theorem n539_pure : n539.noAsk=true := by simp only [n539,Prim.noAsk,n537_pure,n538_pure] <;> rfl
def n540 : Prim := .pair n6 n539
theorem n540_pure : n540.noAsk=true := by simp only [n540,Prim.noAsk,n6_pure,n539_pure] <;> rfl
def n541 : Prim := .pair n214 n523
theorem n541_pure : n541.noAsk=true := by simp only [n541,Prim.noAsk,n214_pure,n523_pure] <;> rfl
def n542 : Prim := .pair n522 n541
theorem n542_pure : n542.noAsk=true := by simp only [n542,Prim.noAsk,n522_pure,n541_pure] <;> rfl
def n543 : Prim := .pair n0 n542
theorem n543_pure : n543.noAsk=true := by simp only [n543,Prim.noAsk,n0_pure,n542_pure] <;> rfl
def n544 : Prim := .pair n526 n527
theorem n544_pure : n544.noAsk=true := by simp only [n544,Prim.noAsk,n526_pure,n527_pure] <;> rfl
def n545 : Prim := .comp n19 n544
theorem n545_pure : n545.noAsk=true := by simp only [n545,Prim.noAsk,n19_pure,n544_pure] <;> rfl
def n546 : Prim := .comp n12 n545
theorem n546_pure : n546.noAsk=true := by simp only [n546,Prim.noAsk,n12_pure,n545_pure] <;> rfl
def n547 : Prim := .pair n527 n214
theorem n547_pure : n547.noAsk=true := by simp only [n547,Prim.noAsk,n527_pure,n214_pure] <;> rfl
def n548 : Prim := .pair n525 n547
theorem n548_pure : n548.noAsk=true := by simp only [n548,Prim.noAsk,n525_pure,n547_pure] <;> rfl
def n549 : Prim := .comp n1 n527
theorem n549_pure : n549.noAsk=true := by simp only [n549,Prim.noAsk,n1_pure,n527_pure] <;> rfl
def n550 : Prim := .pair n526 n549
theorem n550_pure : n550.noAsk=true := by simp only [n550,Prim.noAsk,n526_pure,n549_pure] <;> rfl
def n551 : Prim := .pair n525 n550
theorem n551_pure : n551.noAsk=true := by simp only [n551,Prim.noAsk,n525_pure,n550_pure] <;> rfl
def n552 : Prim := .pair n524 n551
theorem n552_pure : n552.noAsk=true := by simp only [n552,Prim.noAsk,n524_pure,n551_pure] <;> rfl
def n553 : Prim := .pair n322 n552
theorem n553_pure : n553.noAsk=true := by simp only [n553,Prim.noAsk,n322_pure,n552_pure] <;> rfl
def n554 : Prim := .pair n553 n523
theorem n554_pure : n554.noAsk=true := by simp only [n554,Prim.noAsk,n553_pure,n523_pure] <;> rfl
def n555 : Prim := .comp n1 n554
theorem n555_pure : n555.noAsk=true := by simp only [n555,Prim.noAsk,n1_pure,n554_pure] <;> rfl
def n556 : Prim := .pair n548 n555
theorem n556_pure : n556.noAsk=true := by simp only [n556,Prim.noAsk,n548_pure,n555_pure] <;> rfl
def n557 : Prim := .pair n524 n556
theorem n557_pure : n557.noAsk=true := by simp only [n557,Prim.noAsk,n524_pure,n556_pure] <;> rfl
def n558 : Prim := .pair n0 n557
theorem n558_pure : n558.noAsk=true := by simp only [n558,Prim.noAsk,n0_pure,n557_pure] <;> rfl
def n559 : Prim := .pair n214 n538
theorem n559_pure : n559.noAsk=true := by simp only [n559,Prim.noAsk,n214_pure,n538_pure] <;> rfl
def n560 : Prim := .pair n6 n559
theorem n560_pure : n560.noAsk=true := by simp only [n560,Prim.noAsk,n6_pure,n559_pure] <;> rfl
def n561 : Prim := .comp n558 n2
theorem n561_pure : n561.noAsk=true := by simp only [n561,Prim.noAsk,n558_pure,n2_pure] <;> rfl
def n562 : Prim := .prec n0 n561
theorem n562_pure : n562.noAsk=true := by simp only [n562,Prim.noAsk,n0_pure,n561_pure] <;> rfl
def n563 : Prim := .comp n12 n546
theorem n563_pure : n563.noAsk=true := by simp only [n563,Prim.noAsk,n12_pure,n546_pure] <;> rfl
def n564 : Prim := .pair n5 n563
theorem n564_pure : n564.noAsk=true := by simp only [n564,Prim.noAsk,n5_pure,n563_pure] <;> rfl
def n565 : Prim := .comp n562 n564
theorem n565_pure : n565.noAsk=true := by simp only [n565,Prim.noAsk,n562_pure,n564_pure] <;> rfl
def n566 : Prim := .comp n14 n546
theorem n566_pure : n566.noAsk=true := by simp only [n566,Prim.noAsk,n14_pure,n546_pure] <;> rfl
def n567 : Prim := .comp n560 n2
theorem n567_pure : n567.noAsk=true := by simp only [n567,Prim.noAsk,n560_pure,n2_pure] <;> rfl
def n568 : Prim := .prec n0 n567
theorem n568_pure : n568.noAsk=true := by simp only [n568,Prim.noAsk,n0_pure,n567_pure] <;> rfl
def n569 : Prim := .comp n12 n566
theorem n569_pure : n569.noAsk=true := by simp only [n569,Prim.noAsk,n12_pure,n566_pure] <;> rfl
def n570 : Prim := .pair n5 n569
theorem n570_pure : n570.noAsk=true := by simp only [n570,Prim.noAsk,n5_pure,n569_pure] <;> rfl
def n571 : Prim := .comp n568 n570
theorem n571_pure : n571.noAsk=true := by simp only [n571,Prim.noAsk,n568_pure,n570_pure] <;> rfl
def n572 : Prim := .pair n565 n571
theorem n572_pure : n572.noAsk=true := by simp only [n572,Prim.noAsk,n565_pure,n571_pure] <;> rfl
def n573 : Prim := .comp n17 n572
theorem n573_pure : n573.noAsk=true := by simp only [n573,Prim.noAsk,n17_pure,n572_pure] <;> rfl
def n574 : Prim := .pair n214 n0
theorem n574_pure : n574.noAsk=true := by simp only [n574,Prim.noAsk,n214_pure,n0_pure] <;> rfl
def n575 : Prim := .comp n19 n574
theorem n575_pure : n575.noAsk=true := by simp only [n575,Prim.noAsk,n19_pure,n574_pure] <;> rfl
def n576 : Prim := .pair n0 n214
theorem n576_pure : n576.noAsk=true := by simp only [n576,Prim.noAsk,n0_pure,n214_pure] <;> rfl
def n577 : Prim := .comp n19 n576
theorem n577_pure : n577.noAsk=true := by simp only [n577,Prim.noAsk,n19_pure,n576_pure] <;> rfl
def n578 : Prim := .pair n575 n577
theorem n578_pure : n578.noAsk=true := by simp only [n578,Prim.noAsk,n575_pure,n577_pure] <;> rfl
def n579 : Prim := .comp n17 n578
theorem n579_pure : n579.noAsk=true := by simp only [n579,Prim.noAsk,n17_pure,n578_pure] <;> rfl
def n580 : Prim := .comp n14 n579
theorem n580_pure : n580.noAsk=true := by simp only [n580,Prim.noAsk,n14_pure,n579_pure] <;> rfl
def n581 : Prim := .pair n528 n538
theorem n581_pure : n581.noAsk=true := by simp only [n581,Prim.noAsk,n528_pure,n538_pure] <;> rfl
def n582 : Prim := .pair n6 n581
theorem n582_pure : n582.noAsk=true := by simp only [n582,Prim.noAsk,n6_pure,n581_pure] <;> rfl
def n583 : Prim := .comp n1 n528
theorem n583_pure : n583.noAsk=true := by simp only [n583,Prim.noAsk,n1_pure,n528_pure] <;> rfl
def n584 : Prim := .pair n525 n583
theorem n584_pure : n584.noAsk=true := by simp only [n584,Prim.noAsk,n525_pure,n583_pure] <;> rfl
def n585 : Prim := .pair n524 n584
theorem n585_pure : n585.noAsk=true := by simp only [n585,Prim.noAsk,n524_pure,n584_pure] <;> rfl
def n586 : Prim := .pair n95 n585
theorem n586_pure : n586.noAsk=true := by simp only [n586,Prim.noAsk,n95_pure,n585_pure] <;> rfl
def n587 : Prim := .pair n586 n523
theorem n587_pure : n587.noAsk=true := by simp only [n587,Prim.noAsk,n586_pure,n523_pure] <;> rfl
def n588 : Prim := .comp n1 n587
theorem n588_pure : n588.noAsk=true := by simp only [n588,Prim.noAsk,n1_pure,n587_pure] <;> rfl
def n589 : Prim := .pair n584 n588
theorem n589_pure : n589.noAsk=true := by simp only [n589,Prim.noAsk,n584_pure,n588_pure] <;> rfl
def n590 : Prim := .pair n524 n589
theorem n590_pure : n590.noAsk=true := by simp only [n590,Prim.noAsk,n524_pure,n589_pure] <;> rfl
def n591 : Prim := .pair n0 n590
theorem n591_pure : n591.noAsk=true := by simp only [n591,Prim.noAsk,n0_pure,n590_pure] <;> rfl
def n592 : Prim := .comp n582 n2
theorem n592_pure : n592.noAsk=true := by simp only [n592,Prim.noAsk,n582_pure,n2_pure] <;> rfl
def n593 : Prim := .prec n0 n592
theorem n593_pure : n593.noAsk=true := by simp only [n593,Prim.noAsk,n0_pure,n592_pure] <;> rfl
def n594 : Prim := .comp n12 n580
theorem n594_pure : n594.noAsk=true := by simp only [n594,Prim.noAsk,n12_pure,n580_pure] <;> rfl
def n595 : Prim := .pair n5 n594
theorem n595_pure : n595.noAsk=true := by simp only [n595,Prim.noAsk,n5_pure,n594_pure] <;> rfl
def n596 : Prim := .comp n593 n595
theorem n596_pure : n596.noAsk=true := by simp only [n596,Prim.noAsk,n593_pure,n595_pure] <;> rfl
def n597 : Prim := .comp n14 n580
theorem n597_pure : n597.noAsk=true := by simp only [n597,Prim.noAsk,n14_pure,n580_pure] <;> rfl
def n598 : Prim := .comp n591 n2
theorem n598_pure : n598.noAsk=true := by simp only [n598,Prim.noAsk,n591_pure,n2_pure] <;> rfl
def n599 : Prim := .prec n0 n598
theorem n599_pure : n599.noAsk=true := by simp only [n599,Prim.noAsk,n0_pure,n598_pure] <;> rfl
def n600 : Prim := .comp n12 n597
theorem n600_pure : n600.noAsk=true := by simp only [n600,Prim.noAsk,n12_pure,n597_pure] <;> rfl
def n601 : Prim := .pair n5 n600
theorem n601_pure : n601.noAsk=true := by simp only [n601,Prim.noAsk,n5_pure,n600_pure] <;> rfl
def n602 : Prim := .comp n599 n601
theorem n602_pure : n602.noAsk=true := by simp only [n602,Prim.noAsk,n599_pure,n601_pure] <;> rfl
def n603 : Prim := .pair n596 n602
theorem n603_pure : n603.noAsk=true := by simp only [n603,Prim.noAsk,n596_pure,n602_pure] <;> rfl
def n604 : Prim := .comp n17 n603
theorem n604_pure : n604.noAsk=true := by simp only [n604,Prim.noAsk,n17_pure,n603_pure] <;> rfl
def n605 : Prim := .pair n521 n95
theorem n605_pure : n605.noAsk=true := by simp only [n605,Prim.noAsk,n521_pure,n95_pure] <;> rfl
def n606 : Prim := .comp n19 n605
theorem n606_pure : n606.noAsk=true := by simp only [n606,Prim.noAsk,n19_pure,n605_pure] <;> rfl
def n607 : Prim := .pair n95 n521
theorem n607_pure : n607.noAsk=true := by simp only [n607,Prim.noAsk,n95_pure,n521_pure] <;> rfl
def n608 : Prim := .comp n19 n607
theorem n608_pure : n608.noAsk=true := by simp only [n608,Prim.noAsk,n19_pure,n607_pure] <;> rfl
def n609 : Prim := .pair n606 n608
theorem n609_pure : n609.noAsk=true := by simp only [n609,Prim.noAsk,n606_pure,n608_pure] <;> rfl
def n610 : Prim := .comp n17 n609
theorem n610_pure : n610.noAsk=true := by simp only [n610,Prim.noAsk,n17_pure,n609_pure] <;> rfl
def n611 : Prim := .comp n14 n610
theorem n611_pure : n611.noAsk=true := by simp only [n611,Prim.noAsk,n14_pure,n610_pure] <;> rfl
def n612 : Prim := .comp n604 n2
theorem n612_pure : n612.noAsk=true := by simp only [n612,Prim.noAsk,n604_pure,n2_pure] <;> rfl
def n613 : Prim := .prec n0 n612
theorem n613_pure : n613.noAsk=true := by simp only [n613,Prim.noAsk,n0_pure,n612_pure] <;> rfl
def n614 : Prim := .comp n12 n611
theorem n614_pure : n614.noAsk=true := by simp only [n614,Prim.noAsk,n12_pure,n611_pure] <;> rfl
def n615 : Prim := .pair n5 n614
theorem n615_pure : n615.noAsk=true := by simp only [n615,Prim.noAsk,n5_pure,n614_pure] <;> rfl
def n616 : Prim := .comp n613 n615
theorem n616_pure : n616.noAsk=true := by simp only [n616,Prim.noAsk,n613_pure,n615_pure] <;> rfl
def n617 : Prim := .comp n14 n611
theorem n617_pure : n617.noAsk=true := by simp only [n617,Prim.noAsk,n14_pure,n611_pure] <;> rfl
def n618 : Prim := .comp n12 n617
theorem n618_pure : n618.noAsk=true := by simp only [n618,Prim.noAsk,n12_pure,n617_pure] <;> rfl
def n619 : Prim := .pair n5 n618
theorem n619_pure : n619.noAsk=true := by simp only [n619,Prim.noAsk,n5_pure,n618_pure] <;> rfl
def n620 : Prim := .comp n353 n619
theorem n620_pure : n620.noAsk=true := by simp only [n620,Prim.noAsk,n353_pure,n619_pure] <;> rfl
def n621 : Prim := .pair n616 n620
theorem n621_pure : n621.noAsk=true := by simp only [n621,Prim.noAsk,n616_pure,n620_pure] <;> rfl
def n622 : Prim := .comp n17 n621
theorem n622_pure : n622.noAsk=true := by simp only [n622,Prim.noAsk,n17_pure,n621_pure] <;> rfl
def n623 : Prim := .pair n521 n322
theorem n623_pure : n623.noAsk=true := by simp only [n623,Prim.noAsk,n521_pure,n322_pure] <;> rfl
def n624 : Prim := .comp n19 n623
theorem n624_pure : n624.noAsk=true := by simp only [n624,Prim.noAsk,n19_pure,n623_pure] <;> rfl
def n625 : Prim := .pair n322 n521
theorem n625_pure : n625.noAsk=true := by simp only [n625,Prim.noAsk,n322_pure,n521_pure] <;> rfl
def n626 : Prim := .comp n19 n625
theorem n626_pure : n626.noAsk=true := by simp only [n626,Prim.noAsk,n19_pure,n625_pure] <;> rfl
def n627 : Prim := .pair n624 n626
theorem n627_pure : n627.noAsk=true := by simp only [n627,Prim.noAsk,n624_pure,n626_pure] <;> rfl
def n628 : Prim := .comp n17 n627
theorem n628_pure : n628.noAsk=true := by simp only [n628,Prim.noAsk,n17_pure,n627_pure] <;> rfl
def n629 : Prim := .comp n14 n628
theorem n629_pure : n629.noAsk=true := by simp only [n629,Prim.noAsk,n14_pure,n628_pure] <;> rfl
def n630 : Prim := .comp n573 n2
theorem n630_pure : n630.noAsk=true := by simp only [n630,Prim.noAsk,n573_pure,n2_pure] <;> rfl
def n631 : Prim := .prec n0 n630
theorem n631_pure : n631.noAsk=true := by simp only [n631,Prim.noAsk,n0_pure,n630_pure] <;> rfl
def n632 : Prim := .comp n12 n629
theorem n632_pure : n632.noAsk=true := by simp only [n632,Prim.noAsk,n12_pure,n629_pure] <;> rfl
def n633 : Prim := .pair n5 n632
theorem n633_pure : n633.noAsk=true := by simp only [n633,Prim.noAsk,n5_pure,n632_pure] <;> rfl
def n634 : Prim := .comp n631 n633
theorem n634_pure : n634.noAsk=true := by simp only [n634,Prim.noAsk,n631_pure,n633_pure] <;> rfl
def n635 : Prim := .comp n14 n629
theorem n635_pure : n635.noAsk=true := by simp only [n635,Prim.noAsk,n14_pure,n629_pure] <;> rfl
def n636 : Prim := .comp n622 n2
theorem n636_pure : n636.noAsk=true := by simp only [n636,Prim.noAsk,n622_pure,n2_pure] <;> rfl
def n637 : Prim := .prec n0 n636
theorem n637_pure : n637.noAsk=true := by simp only [n637,Prim.noAsk,n0_pure,n636_pure] <;> rfl
def n638 : Prim := .comp n12 n635
theorem n638_pure : n638.noAsk=true := by simp only [n638,Prim.noAsk,n12_pure,n635_pure] <;> rfl
def n639 : Prim := .pair n5 n638
theorem n639_pure : n639.noAsk=true := by simp only [n639,Prim.noAsk,n5_pure,n638_pure] <;> rfl
def n640 : Prim := .comp n637 n639
theorem n640_pure : n640.noAsk=true := by simp only [n640,Prim.noAsk,n637_pure,n639_pure] <;> rfl
def n641 : Prim := .pair n634 n640
theorem n641_pure : n641.noAsk=true := by simp only [n641,Prim.noAsk,n634_pure,n640_pure] <;> rfl
def n642 : Prim := .comp n17 n641
theorem n642_pure : n642.noAsk=true := by simp only [n642,Prim.noAsk,n17_pure,n641_pure] <;> rfl
def n643 : Prim := .pair n521 n94
theorem n643_pure : n643.noAsk=true := by simp only [n643,Prim.noAsk,n521_pure,n94_pure] <;> rfl
def n644 : Prim := .comp n19 n643
theorem n644_pure : n644.noAsk=true := by simp only [n644,Prim.noAsk,n19_pure,n643_pure] <;> rfl
def n645 : Prim := .pair n94 n521
theorem n645_pure : n645.noAsk=true := by simp only [n645,Prim.noAsk,n94_pure,n521_pure] <;> rfl
def n646 : Prim := .comp n19 n645
theorem n646_pure : n646.noAsk=true := by simp only [n646,Prim.noAsk,n19_pure,n645_pure] <;> rfl
def n647 : Prim := .pair n644 n646
theorem n647_pure : n647.noAsk=true := by simp only [n647,Prim.noAsk,n644_pure,n646_pure] <;> rfl
def n648 : Prim := .comp n17 n647
theorem n648_pure : n648.noAsk=true := by simp only [n648,Prim.noAsk,n17_pure,n647_pure] <;> rfl
def n649 : Prim := .comp n14 n648
theorem n649_pure : n649.noAsk=true := by simp only [n649,Prim.noAsk,n14_pure,n648_pure] <;> rfl
def n650 : Prim := .comp n543 n2
theorem n650_pure : n650.noAsk=true := by simp only [n650,Prim.noAsk,n543_pure,n2_pure] <;> rfl
def n651 : Prim := .prec n0 n650
theorem n651_pure : n651.noAsk=true := by simp only [n651,Prim.noAsk,n0_pure,n650_pure] <;> rfl
def n652 : Prim := .comp n12 n649
theorem n652_pure : n652.noAsk=true := by simp only [n652,Prim.noAsk,n12_pure,n649_pure] <;> rfl
def n653 : Prim := .pair n5 n652
theorem n653_pure : n653.noAsk=true := by simp only [n653,Prim.noAsk,n5_pure,n652_pure] <;> rfl
def n654 : Prim := .comp n651 n653
theorem n654_pure : n654.noAsk=true := by simp only [n654,Prim.noAsk,n651_pure,n653_pure] <;> rfl
def n655 : Prim := .comp n14 n649
theorem n655_pure : n655.noAsk=true := by simp only [n655,Prim.noAsk,n14_pure,n649_pure] <;> rfl
def n656 : Prim := .comp n642 n2
theorem n656_pure : n656.noAsk=true := by simp only [n656,Prim.noAsk,n642_pure,n2_pure] <;> rfl
def n657 : Prim := .prec n0 n656
theorem n657_pure : n657.noAsk=true := by simp only [n657,Prim.noAsk,n0_pure,n656_pure] <;> rfl
def n658 : Prim := .comp n12 n655
theorem n658_pure : n658.noAsk=true := by simp only [n658,Prim.noAsk,n12_pure,n655_pure] <;> rfl
def n659 : Prim := .pair n5 n658
theorem n659_pure : n659.noAsk=true := by simp only [n659,Prim.noAsk,n5_pure,n658_pure] <;> rfl
def n660 : Prim := .comp n657 n659
theorem n660_pure : n660.noAsk=true := by simp only [n660,Prim.noAsk,n657_pure,n659_pure] <;> rfl
def n661 : Prim := .pair n654 n660
theorem n661_pure : n661.noAsk=true := by simp only [n661,Prim.noAsk,n654_pure,n660_pure] <;> rfl
def n662 : Prim := .comp n17 n661
theorem n662_pure : n662.noAsk=true := by simp only [n662,Prim.noAsk,n17_pure,n661_pure] <;> rfl
def n663 : Prim := .pair n521 n6
theorem n663_pure : n663.noAsk=true := by simp only [n663,Prim.noAsk,n521_pure,n6_pure] <;> rfl
def n664 : Prim := .comp n19 n663
theorem n664_pure : n664.noAsk=true := by simp only [n664,Prim.noAsk,n19_pure,n663_pure] <;> rfl
def n665 : Prim := .pair n6 n521
theorem n665_pure : n665.noAsk=true := by simp only [n665,Prim.noAsk,n6_pure,n521_pure] <;> rfl
def n666 : Prim := .comp n19 n665
theorem n666_pure : n666.noAsk=true := by simp only [n666,Prim.noAsk,n19_pure,n665_pure] <;> rfl
def n667 : Prim := .pair n664 n666
theorem n667_pure : n667.noAsk=true := by simp only [n667,Prim.noAsk,n664_pure,n666_pure] <;> rfl
def n668 : Prim := .comp n17 n667
theorem n668_pure : n668.noAsk=true := by simp only [n668,Prim.noAsk,n17_pure,n667_pure] <;> rfl
def n669 : Prim := .comp n14 n668
theorem n669_pure : n669.noAsk=true := by simp only [n669,Prim.noAsk,n14_pure,n668_pure] <;> rfl
def n670 : Prim := .comp n540 n2
theorem n670_pure : n670.noAsk=true := by simp only [n670,Prim.noAsk,n540_pure,n2_pure] <;> rfl
def n671 : Prim := .prec n0 n670
theorem n671_pure : n671.noAsk=true := by simp only [n671,Prim.noAsk,n0_pure,n670_pure] <;> rfl
def n672 : Prim := .comp n12 n669
theorem n672_pure : n672.noAsk=true := by simp only [n672,Prim.noAsk,n12_pure,n669_pure] <;> rfl
def n673 : Prim := .pair n5 n672
theorem n673_pure : n673.noAsk=true := by simp only [n673,Prim.noAsk,n5_pure,n672_pure] <;> rfl
def n674 : Prim := .comp n671 n673
theorem n674_pure : n674.noAsk=true := by simp only [n674,Prim.noAsk,n671_pure,n673_pure] <;> rfl
def n675 : Prim := .comp n14 n669
theorem n675_pure : n675.noAsk=true := by simp only [n675,Prim.noAsk,n14_pure,n669_pure] <;> rfl
def n676 : Prim := .comp n662 n2
theorem n676_pure : n676.noAsk=true := by simp only [n676,Prim.noAsk,n662_pure,n2_pure] <;> rfl
def n677 : Prim := .prec n0 n676
theorem n677_pure : n677.noAsk=true := by simp only [n677,Prim.noAsk,n0_pure,n676_pure] <;> rfl
def n678 : Prim := .comp n12 n675
theorem n678_pure : n678.noAsk=true := by simp only [n678,Prim.noAsk,n12_pure,n675_pure] <;> rfl
def n679 : Prim := .pair n5 n678
theorem n679_pure : n679.noAsk=true := by simp only [n679,Prim.noAsk,n5_pure,n678_pure] <;> rfl
def n680 : Prim := .comp n677 n679
theorem n680_pure : n680.noAsk=true := by simp only [n680,Prim.noAsk,n677_pure,n679_pure] <;> rfl
def n681 : Prim := .pair n674 n680
theorem n681_pure : n681.noAsk=true := by simp only [n681,Prim.noAsk,n674_pure,n680_pure] <;> rfl
def n682 : Prim := .comp n17 n681
theorem n682_pure : n682.noAsk=true := by simp only [n682,Prim.noAsk,n17_pure,n681_pure] <;> rfl
def n683 : Prim := .pair n521 n0
theorem n683_pure : n683.noAsk=true := by simp only [n683,Prim.noAsk,n521_pure,n0_pure] <;> rfl
def n684 : Prim := .comp n19 n683
theorem n684_pure : n684.noAsk=true := by simp only [n684,Prim.noAsk,n19_pure,n683_pure] <;> rfl
def n685 : Prim := .pair n0 n521
theorem n685_pure : n685.noAsk=true := by simp only [n685,Prim.noAsk,n0_pure,n521_pure] <;> rfl
def n686 : Prim := .comp n19 n685
theorem n686_pure : n686.noAsk=true := by simp only [n686,Prim.noAsk,n19_pure,n685_pure] <;> rfl
def n687 : Prim := .pair n684 n686
theorem n687_pure : n687.noAsk=true := by simp only [n687,Prim.noAsk,n684_pure,n686_pure] <;> rfl
def n688 : Prim := .comp n17 n687
theorem n688_pure : n688.noAsk=true := by simp only [n688,Prim.noAsk,n17_pure,n687_pure] <;> rfl
def n689 : Prim := .comp n14 n688
theorem n689_pure : n689.noAsk=true := by simp only [n689,Prim.noAsk,n14_pure,n688_pure] <;> rfl
def n690 : Prim := .comp n536 n2
theorem n690_pure : n690.noAsk=true := by simp only [n690,Prim.noAsk,n536_pure,n2_pure] <;> rfl
def n691 : Prim := .prec n0 n690
theorem n691_pure : n691.noAsk=true := by simp only [n691,Prim.noAsk,n0_pure,n690_pure] <;> rfl
def n692 : Prim := .comp n12 n689
theorem n692_pure : n692.noAsk=true := by simp only [n692,Prim.noAsk,n12_pure,n689_pure] <;> rfl
def n693 : Prim := .pair n5 n692
theorem n693_pure : n693.noAsk=true := by simp only [n693,Prim.noAsk,n5_pure,n692_pure] <;> rfl
def n694 : Prim := .comp n691 n693
theorem n694_pure : n694.noAsk=true := by simp only [n694,Prim.noAsk,n691_pure,n693_pure] <;> rfl
def n695 : Prim := .comp n14 n689
theorem n695_pure : n695.noAsk=true := by simp only [n695,Prim.noAsk,n14_pure,n689_pure] <;> rfl
def n696 : Prim := .comp n682 n2
theorem n696_pure : n696.noAsk=true := by simp only [n696,Prim.noAsk,n682_pure,n2_pure] <;> rfl
def n697 : Prim := .prec n0 n696
theorem n697_pure : n697.noAsk=true := by simp only [n697,Prim.noAsk,n0_pure,n696_pure] <;> rfl
def n698 : Prim := .comp n12 n695
theorem n698_pure : n698.noAsk=true := by simp only [n698,Prim.noAsk,n12_pure,n695_pure] <;> rfl
def n699 : Prim := .pair n5 n698
theorem n699_pure : n699.noAsk=true := by simp only [n699,Prim.noAsk,n5_pure,n698_pure] <;> rfl
def n700 : Prim := .comp n697 n699
theorem n700_pure : n700.noAsk=true := by simp only [n700,Prim.noAsk,n697_pure,n699_pure] <;> rfl
def n701 : Prim := .pair n694 n700
theorem n701_pure : n701.noAsk=true := by simp only [n701,Prim.noAsk,n694_pure,n700_pure] <;> rfl
def n702 : Prim := .comp n17 n701
theorem n702_pure : n702.noAsk=true := by simp only [n702,Prim.noAsk,n17_pure,n701_pure] <;> rfl
def n703 : Prim := .pair n218 n0
theorem n703_pure : n703.noAsk=true := by simp only [n703,Prim.noAsk,n218_pure,n0_pure] <;> rfl
def n704 : Prim := .comp n19 n703
theorem n704_pure : n704.noAsk=true := by simp only [n704,Prim.noAsk,n19_pure,n703_pure] <;> rfl
def n705 : Prim := .comp n19 n292
theorem n705_pure : n705.noAsk=true := by simp only [n705,Prim.noAsk,n19_pure,n292_pure] <;> rfl
def n706 : Prim := .pair n704 n705
theorem n706_pure : n706.noAsk=true := by simp only [n706,Prim.noAsk,n704_pure,n705_pure] <;> rfl
def n707 : Prim := .comp n17 n706
theorem n707_pure : n707.noAsk=true := by simp only [n707,Prim.noAsk,n17_pure,n706_pure] <;> rfl
def n708 : Prim := .comp n14 n707
theorem n708_pure : n708.noAsk=true := by simp only [n708,Prim.noAsk,n14_pure,n707_pure] <;> rfl
def n709 : Prim := .pair n214 n25
theorem n709_pure : n709.noAsk=true := by simp only [n709,Prim.noAsk,n214_pure,n25_pure] <;> rfl
def n710 : Prim := .pair n94 n709
theorem n710_pure : n710.noAsk=true := by simp only [n710,Prim.noAsk,n94_pure,n709_pure] <;> rfl
def n711 : Prim := .comp n710 n2
theorem n711_pure : n711.noAsk=true := by simp only [n711,Prim.noAsk,n710_pure,n2_pure] <;> rfl
def n712 : Prim := .prec n0 n711
theorem n712_pure : n712.noAsk=true := by simp only [n712,Prim.noAsk,n0_pure,n711_pure] <;> rfl
def n713 : Prim := .comp n12 n708
theorem n713_pure : n713.noAsk=true := by simp only [n713,Prim.noAsk,n12_pure,n708_pure] <;> rfl
def n714 : Prim := .pair n5 n713
theorem n714_pure : n714.noAsk=true := by simp only [n714,Prim.noAsk,n5_pure,n713_pure] <;> rfl
def n715 : Prim := .comp n712 n714
theorem n715_pure : n715.noAsk=true := by simp only [n715,Prim.noAsk,n712_pure,n714_pure] <;> rfl
def n716 : Prim := .comp n14 n708
theorem n716_pure : n716.noAsk=true := by simp only [n716,Prim.noAsk,n14_pure,n708_pure] <;> rfl
def n717 : Prim := .comp n702 n2
theorem n717_pure : n717.noAsk=true := by simp only [n717,Prim.noAsk,n702_pure,n2_pure] <;> rfl
def n718 : Prim := .prec n0 n717
theorem n718_pure : n718.noAsk=true := by simp only [n718,Prim.noAsk,n0_pure,n717_pure] <;> rfl
def n719 : Prim := .comp n12 n716
theorem n719_pure : n719.noAsk=true := by simp only [n719,Prim.noAsk,n12_pure,n716_pure] <;> rfl
def n720 : Prim := .pair n5 n719
theorem n720_pure : n720.noAsk=true := by simp only [n720,Prim.noAsk,n5_pure,n719_pure] <;> rfl
def n721 : Prim := .comp n718 n720
theorem n721_pure : n721.noAsk=true := by simp only [n721,Prim.noAsk,n718_pure,n720_pure] <;> rfl
def n722 : Prim := .pair n715 n721
theorem n722_pure : n722.noAsk=true := by simp only [n722,Prim.noAsk,n715_pure,n721_pure] <;> rfl
def n723 : Prim := .comp n17 n722
theorem n723_pure : n723.noAsk=true := by simp only [n723,Prim.noAsk,n17_pure,n722_pure] <;> rfl
def n724 : Prim := .pair n213 n0
theorem n724_pure : n724.noAsk=true := by simp only [n724,Prim.noAsk,n213_pure,n0_pure] <;> rfl
def n725 : Prim := .comp n19 n724
theorem n725_pure : n725.noAsk=true := by simp only [n725,Prim.noAsk,n19_pure,n724_pure] <;> rfl
def n726 : Prim := .pair n0 n213
theorem n726_pure : n726.noAsk=true := by simp only [n726,Prim.noAsk,n0_pure,n213_pure] <;> rfl
def n727 : Prim := .comp n19 n726
theorem n727_pure : n727.noAsk=true := by simp only [n727,Prim.noAsk,n19_pure,n726_pure] <;> rfl
def n728 : Prim := .pair n725 n727
theorem n728_pure : n728.noAsk=true := by simp only [n728,Prim.noAsk,n725_pure,n727_pure] <;> rfl
def n729 : Prim := .comp n17 n728
theorem n729_pure : n729.noAsk=true := by simp only [n729,Prim.noAsk,n17_pure,n728_pure] <;> rfl
def n730 : Prim := .comp n14 n729
theorem n730_pure : n730.noAsk=true := by simp only [n730,Prim.noAsk,n14_pure,n729_pure] <;> rfl
def n731 : Prim := .pair n213 n6
theorem n731_pure : n731.noAsk=true := by simp only [n731,Prim.noAsk,n213_pure,n6_pure] <;> rfl
def n732 : Prim := .comp n19 n731
theorem n732_pure : n732.noAsk=true := by simp only [n732,Prim.noAsk,n19_pure,n731_pure] <;> rfl
def n733 : Prim := .pair n6 n213
theorem n733_pure : n733.noAsk=true := by simp only [n733,Prim.noAsk,n6_pure,n213_pure] <;> rfl
def n734 : Prim := .comp n19 n733
theorem n734_pure : n734.noAsk=true := by simp only [n734,Prim.noAsk,n19_pure,n733_pure] <;> rfl
def n735 : Prim := .pair n732 n734
theorem n735_pure : n735.noAsk=true := by simp only [n735,Prim.noAsk,n732_pure,n734_pure] <;> rfl
def n736 : Prim := .comp n17 n735
theorem n736_pure : n736.noAsk=true := by simp only [n736,Prim.noAsk,n17_pure,n735_pure] <;> rfl
def n737 : Prim := .comp n14 n736
theorem n737_pure : n737.noAsk=true := by simp only [n737,Prim.noAsk,n14_pure,n736_pure] <;> rfl
def n738 : Prim := .comp n723 n2
theorem n738_pure : n738.noAsk=true := by simp only [n738,Prim.noAsk,n723_pure,n2_pure] <;> rfl
def n739 : Prim := .prec n0 n738
theorem n739_pure : n739.noAsk=true := by simp only [n739,Prim.noAsk,n0_pure,n738_pure] <;> rfl
def n740 : Prim := .comp n12 n737
theorem n740_pure : n740.noAsk=true := by simp only [n740,Prim.noAsk,n12_pure,n737_pure] <;> rfl
def n741 : Prim := .pair n5 n740
theorem n741_pure : n741.noAsk=true := by simp only [n741,Prim.noAsk,n5_pure,n740_pure] <;> rfl
def n742 : Prim := .comp n739 n741
theorem n742_pure : n742.noAsk=true := by simp only [n742,Prim.noAsk,n739_pure,n741_pure] <;> rfl
def n743 : Prim := .comp n14 n737
theorem n743_pure : n743.noAsk=true := by simp only [n743,Prim.noAsk,n14_pure,n737_pure] <;> rfl
def n744 : Prim := .comp n12 n743
theorem n744_pure : n744.noAsk=true := by simp only [n744,Prim.noAsk,n12_pure,n743_pure] <;> rfl
def n745 : Prim := .pair n5 n744
theorem n745_pure : n745.noAsk=true := by simp only [n745,Prim.noAsk,n5_pure,n744_pure] <;> rfl
def n746 : Prim := .comp n193 n745
theorem n746_pure : n746.noAsk=true := by simp only [n746,Prim.noAsk,n193_pure,n745_pure] <;> rfl
def n747 : Prim := .pair n742 n746
theorem n747_pure : n747.noAsk=true := by simp only [n747,Prim.noAsk,n742_pure,n746_pure] <;> rfl
def n748 : Prim := .comp n17 n747
theorem n748_pure : n748.noAsk=true := by simp only [n748,Prim.noAsk,n17_pure,n747_pure] <;> rfl
def n749 : Prim := .comp n519 n2
def n750 : Prim := .prec n0 n749
def n751 : Prim := .comp n12 n730
theorem n751_pure : n751.noAsk=true := by simp only [n751,Prim.noAsk,n12_pure,n730_pure] <;> rfl
def n752 : Prim := .pair n5 n751
theorem n752_pure : n752.noAsk=true := by simp only [n752,Prim.noAsk,n5_pure,n751_pure] <;> rfl
def n753 : Prim := .comp n750 n752
def n754 : Prim := .comp n14 n730
theorem n754_pure : n754.noAsk=true := by simp only [n754,Prim.noAsk,n14_pure,n730_pure] <;> rfl
def n755 : Prim := .comp n748 n2
theorem n755_pure : n755.noAsk=true := by simp only [n755,Prim.noAsk,n748_pure,n2_pure] <;> rfl
def n756 : Prim := .prec n0 n755
theorem n756_pure : n756.noAsk=true := by simp only [n756,Prim.noAsk,n0_pure,n755_pure] <;> rfl
def n757 : Prim := .comp n12 n754
theorem n757_pure : n757.noAsk=true := by simp only [n757,Prim.noAsk,n12_pure,n754_pure] <;> rfl
def n758 : Prim := .pair n5 n757
theorem n758_pure : n758.noAsk=true := by simp only [n758,Prim.noAsk,n5_pure,n757_pure] <;> rfl
def n759 : Prim := .comp n756 n758
theorem n759_pure : n759.noAsk=true := by simp only [n759,Prim.noAsk,n756_pure,n758_pure] <;> rfl
def n760 : Prim := .pair n753 n759
def n761 : Prim := .comp n17 n760
def n762 : Prim := .comp n212 n61
theorem n762_pure : n762.noAsk=true := by simp only [n762,Prim.noAsk,n212_pure,n61_pure] <;> rfl
def n763 : Prim := .pair n215 n0
theorem n763_pure : n763.noAsk=true := by simp only [n763,Prim.noAsk,n215_pure,n0_pure] <;> rfl
def n764 : Prim := .pair n61 n763
theorem n764_pure : n764.noAsk=true := by simp only [n764,Prim.noAsk,n61_pure,n763_pure] <;> rfl
def n765 : Prim := .pair n0 n764
theorem n765_pure : n765.noAsk=true := by simp only [n765,Prim.noAsk,n0_pure,n764_pure] <;> rfl
def n766 : Prim := .comp n765 n2
theorem n766_pure : n766.noAsk=true := by simp only [n766,Prim.noAsk,n765_pure,n2_pure] <;> rfl
def n767 : Prim := .prec n0 n766
theorem n767_pure : n767.noAsk=true := by simp only [n767,Prim.noAsk,n0_pure,n766_pure] <;> rfl
def n768 : Prim := .comp n12 n762
theorem n768_pure : n768.noAsk=true := by simp only [n768,Prim.noAsk,n12_pure,n762_pure] <;> rfl
def n769 : Prim := .pair n5 n768
theorem n769_pure : n769.noAsk=true := by simp only [n769,Prim.noAsk,n5_pure,n768_pure] <;> rfl
def n770 : Prim := .comp n767 n769
theorem n770_pure : n770.noAsk=true := by simp only [n770,Prim.noAsk,n767_pure,n769_pure] <;> rfl
def n771 : Prim := .comp n14 n762
theorem n771_pure : n771.noAsk=true := by simp only [n771,Prim.noAsk,n14_pure,n762_pure] <;> rfl
def n772 : Prim := .comp n12 n771
theorem n772_pure : n772.noAsk=true := by simp only [n772,Prim.noAsk,n12_pure,n771_pure] <;> rfl
def n773 : Prim := .pair n5 n772
theorem n773_pure : n773.noAsk=true := by simp only [n773,Prim.noAsk,n5_pure,n772_pure] <;> rfl
def n774 : Prim := .comp n353 n773
theorem n774_pure : n774.noAsk=true := by simp only [n774,Prim.noAsk,n353_pure,n773_pure] <;> rfl
def n775 : Prim := .pair n770 n774
theorem n775_pure : n775.noAsk=true := by simp only [n775,Prim.noAsk,n770_pure,n774_pure] <;> rfl
def n776 : Prim := .comp n17 n775
theorem n776_pure : n776.noAsk=true := by simp only [n776,Prim.noAsk,n17_pure,n775_pure] <;> rfl
def n777 : Prim := .comp n59 n2
theorem n777_pure : n777.noAsk=true := by simp only [n777,Prim.noAsk,n59_pure,n2_pure] <;> rfl
def n778 : Prim := .pair n777 n3
theorem n778_pure : n778.noAsk=true := by simp only [n778,Prim.noAsk,n777_pure,n3_pure] <;> rfl
def n779 : Prim := .comp n761 n778
def n780 : Prim := .comp n779 n20
def n781 : Prim := .prec n776 n780
def n782 : Prim := .pair n5 n217
theorem n782_pure : n782.noAsk=true := by simp only [n782,Prim.noAsk,n5_pure,n217_pure] <;> rfl
def n783 : Prim := .comp n781 n782
def n784 : Prim := .pair n59 n94
theorem n784_pure : n784.noAsk=true := by simp only [n784,Prim.noAsk,n59_pure,n94_pure] <;> rfl
def n785 : Prim := .comp n19 n784
theorem n785_pure : n785.noAsk=true := by simp only [n785,Prim.noAsk,n19_pure,n784_pure] <;> rfl
def n786 : Prim := .pair n94 n59
theorem n786_pure : n786.noAsk=true := by simp only [n786,Prim.noAsk,n94_pure,n59_pure] <;> rfl
def n787 : Prim := .comp n19 n786
theorem n787_pure : n787.noAsk=true := by simp only [n787,Prim.noAsk,n19_pure,n786_pure] <;> rfl
def n788 : Prim := .pair n785 n787
theorem n788_pure : n788.noAsk=true := by simp only [n788,Prim.noAsk,n785_pure,n787_pure] <;> rfl
def n789 : Prim := .comp n17 n788
theorem n789_pure : n789.noAsk=true := by simp only [n789,Prim.noAsk,n17_pure,n788_pure] <;> rfl
def n790 : Prim := .comp n14 n789
theorem n790_pure : n790.noAsk=true := by simp only [n790,Prim.noAsk,n14_pure,n789_pure] <;> rfl
def n791 : Prim := .comp n1 n61
theorem n791_pure : n791.noAsk=true := by simp only [n791,Prim.noAsk,n1_pure,n61_pure] <;> rfl
def n792 : Prim := .comp n791 n2
theorem n792_pure : n792.noAsk=true := by simp only [n792,Prim.noAsk,n791_pure,n2_pure] <;> rfl
def n793 : Prim := .prec n0 n792
theorem n793_pure : n793.noAsk=true := by simp only [n793,Prim.noAsk,n0_pure,n792_pure] <;> rfl
def n794 : Prim := .comp n12 n790
theorem n794_pure : n794.noAsk=true := by simp only [n794,Prim.noAsk,n12_pure,n790_pure] <;> rfl
def n795 : Prim := .pair n5 n794
theorem n795_pure : n795.noAsk=true := by simp only [n795,Prim.noAsk,n5_pure,n794_pure] <;> rfl
def n796 : Prim := .comp n793 n795
theorem n796_pure : n796.noAsk=true := by simp only [n796,Prim.noAsk,n793_pure,n795_pure] <;> rfl
def n797 : Prim := .comp n14 n790
theorem n797_pure : n797.noAsk=true := by simp only [n797,Prim.noAsk,n14_pure,n790_pure] <;> rfl
def n798 : Prim := .comp n0 n2
theorem n798_pure : n798.noAsk=true := by simp only [n798,Prim.noAsk,n0_pure,n2_pure] <;> rfl
def n799 : Prim := .prec n0 n798
theorem n799_pure : n799.noAsk=true := by simp only [n799,Prim.noAsk,n0_pure,n798_pure] <;> rfl
def n800 : Prim := .comp n12 n797
theorem n800_pure : n800.noAsk=true := by simp only [n800,Prim.noAsk,n12_pure,n797_pure] <;> rfl
def n801 : Prim := .pair n5 n800
theorem n801_pure : n801.noAsk=true := by simp only [n801,Prim.noAsk,n5_pure,n800_pure] <;> rfl
def n802 : Prim := .comp n799 n801
theorem n802_pure : n802.noAsk=true := by simp only [n802,Prim.noAsk,n799_pure,n801_pure] <;> rfl
def n803 : Prim := .pair n796 n802
theorem n803_pure : n803.noAsk=true := by simp only [n803,Prim.noAsk,n796_pure,n802_pure] <;> rfl
def n804 : Prim := .comp n17 n803
theorem n804_pure : n804.noAsk=true := by simp only [n804,Prim.noAsk,n17_pure,n803_pure] <;> rfl
def n805 : Prim := .comp n804 n783
def n806 : Prim := .pair n192 n3
theorem n806_pure : n806.noAsk=true := by simp only [n806,Prim.noAsk,n192_pure,n3_pure] <;> rfl
def n807 : Prim := .pair n46 n806
theorem n807_pure : n807.noAsk=true := by simp only [n807,Prim.noAsk,n46_pure,n806_pure] <;> rfl
def n808 : Prim := .pair n0 n807
theorem n808_pure : n808.noAsk=true := by simp only [n808,Prim.noAsk,n0_pure,n807_pure] <;> rfl
def n809 : Prim := .comp n805 n808
def n810 : Prim := .comp n12 n809
def n811 : Prim := .comp n14 n810
def n812 : Prim := .comp n10 n809
def n813 : Prim := .comp n2 n46
theorem n813_pure : n813.noAsk=true := by simp only [n813,Prim.noAsk,n2_pure,n46_pure] <;> rfl
def n814 : Prim := .comp n2 n813
theorem n814_pure : n814.noAsk=true := by simp only [n814,Prim.noAsk,n2_pure,n813_pure] <;> rfl
def n815 : Prim := .comp n3 n813
theorem n815_pure : n815.noAsk=true := by simp only [n815,Prim.noAsk,n3_pure,n813_pure] <;> rfl
def n816 : Prim := .comp n3 n46
theorem n816_pure : n816.noAsk=true := by simp only [n816,Prim.noAsk,n3_pure,n46_pure] <;> rfl
def n817 : Prim := .comp n2 n192
theorem n817_pure : n817.noAsk=true := by simp only [n817,Prim.noAsk,n2_pure,n192_pure] <;> rfl
def n818 : Prim := .comp n62 n3
theorem n818_pure : n818.noAsk=true := by simp only [n818,Prim.noAsk,n62_pure,n3_pure] <;> rfl
def n819 : Prim := .comp n87 n213
theorem n819_pure : n819.noAsk=true := by simp only [n819,Prim.noAsk,n87_pure,n213_pure] <;> rfl
def n820 : Prim := .comp n2 n819
theorem n820_pure : n820.noAsk=true := by simp only [n820,Prim.noAsk,n2_pure,n819_pure] <;> rfl
def n821 : Prim := .comp n3 n819
theorem n821_pure : n821.noAsk=true := by simp only [n821,Prim.noAsk,n3_pure,n819_pure] <;> rfl
def n822 : Prim := .comp n2 n821
theorem n822_pure : n822.noAsk=true := by simp only [n822,Prim.noAsk,n2_pure,n821_pure] <;> rfl
def n823 : Prim := .comp n3 n821
theorem n823_pure : n823.noAsk=true := by simp only [n823,Prim.noAsk,n3_pure,n821_pure] <;> rfl
def n824 : Prim := .pair n822 n817
theorem n824_pure : n824.noAsk=true := by simp only [n824,Prim.noAsk,n822_pure,n817_pure] <;> rfl
def n825 : Prim := .pair n815 n824
theorem n825_pure : n825.noAsk=true := by simp only [n825,Prim.noAsk,n815_pure,n824_pure] <;> rfl
def n826 : Prim := .pair n0 n825
theorem n826_pure : n826.noAsk=true := by simp only [n826,Prim.noAsk,n0_pure,n825_pure] <;> rfl
def n827 : Prim := .comp n805 n826
def n828 : Prim := .comp n12 n827
def n829 : Prim := .pair n823 n822
theorem n829_pure : n829.noAsk=true := by simp only [n829,Prim.noAsk,n823_pure,n822_pure] <;> rfl
def n830 : Prim := .pair n829 n817
theorem n830_pure : n830.noAsk=true := by simp only [n830,Prim.noAsk,n829_pure,n817_pure] <;> rfl
def n831 : Prim := .pair n814 n830
theorem n831_pure : n831.noAsk=true := by simp only [n831,Prim.noAsk,n814_pure,n830_pure] <;> rfl
def n832 : Prim := .pair n0 n831
theorem n832_pure : n832.noAsk=true := by simp only [n832,Prim.noAsk,n0_pure,n831_pure] <;> rfl
def n833 : Prim := .comp n805 n832
def n834 : Prim := .comp n12 n833
def n835 : Prim := .pair n820 n0
theorem n835_pure : n835.noAsk=true := by simp only [n835,Prim.noAsk,n820_pure,n0_pure] <;> rfl
def n836 : Prim := .comp n19 n835
theorem n836_pure : n836.noAsk=true := by simp only [n836,Prim.noAsk,n19_pure,n835_pure] <;> rfl
def n837 : Prim := .pair n0 n820
theorem n837_pure : n837.noAsk=true := by simp only [n837,Prim.noAsk,n0_pure,n820_pure] <;> rfl
def n838 : Prim := .comp n19 n837
theorem n838_pure : n838.noAsk=true := by simp only [n838,Prim.noAsk,n19_pure,n837_pure] <;> rfl
def n839 : Prim := .pair n836 n838
theorem n839_pure : n839.noAsk=true := by simp only [n839,Prim.noAsk,n836_pure,n838_pure] <;> rfl
def n840 : Prim := .comp n17 n839
theorem n840_pure : n840.noAsk=true := by simp only [n840,Prim.noAsk,n17_pure,n839_pure] <;> rfl
def n841 : Prim := .comp n14 n840
theorem n841_pure : n841.noAsk=true := by simp only [n841,Prim.noAsk,n14_pure,n840_pure] <;> rfl
def n842 : Prim := .pair n823 n0
theorem n842_pure : n842.noAsk=true := by simp only [n842,Prim.noAsk,n823_pure,n0_pure] <;> rfl
def n843 : Prim := .comp n19 n842
theorem n843_pure : n843.noAsk=true := by simp only [n843,Prim.noAsk,n19_pure,n842_pure] <;> rfl
def n844 : Prim := .pair n0 n823
theorem n844_pure : n844.noAsk=true := by simp only [n844,Prim.noAsk,n0_pure,n823_pure] <;> rfl
def n845 : Prim := .comp n19 n844
theorem n845_pure : n845.noAsk=true := by simp only [n845,Prim.noAsk,n19_pure,n844_pure] <;> rfl
def n846 : Prim := .pair n843 n845
theorem n846_pure : n846.noAsk=true := by simp only [n846,Prim.noAsk,n843_pure,n845_pure] <;> rfl
def n847 : Prim := .comp n17 n846
theorem n847_pure : n847.noAsk=true := by simp only [n847,Prim.noAsk,n17_pure,n846_pure] <;> rfl
def n848 : Prim := .comp n14 n847
theorem n848_pure : n848.noAsk=true := by simp only [n848,Prim.noAsk,n14_pure,n847_pure] <;> rfl
def n849 : Prim := .comp n12 n841
theorem n849_pure : n849.noAsk=true := by simp only [n849,Prim.noAsk,n12_pure,n841_pure] <;> rfl
def n850 : Prim := .comp n12 n848
theorem n850_pure : n850.noAsk=true := by simp only [n850,Prim.noAsk,n12_pure,n848_pure] <;> rfl
def n851 : Prim := .pair n849 n850
theorem n851_pure : n851.noAsk=true := by simp only [n851,Prim.noAsk,n849_pure,n850_pure] <;> rfl
def n852 : Prim := .comp n22 n851
theorem n852_pure : n852.noAsk=true := by simp only [n852,Prim.noAsk,n22_pure,n851_pure] <;> rfl
def n853 : Prim := .pair n820 n6
theorem n853_pure : n853.noAsk=true := by simp only [n853,Prim.noAsk,n820_pure,n6_pure] <;> rfl
def n854 : Prim := .comp n19 n853
theorem n854_pure : n854.noAsk=true := by simp only [n854,Prim.noAsk,n19_pure,n853_pure] <;> rfl
def n855 : Prim := .pair n6 n820
theorem n855_pure : n855.noAsk=true := by simp only [n855,Prim.noAsk,n6_pure,n820_pure] <;> rfl
def n856 : Prim := .comp n19 n855
theorem n856_pure : n856.noAsk=true := by simp only [n856,Prim.noAsk,n19_pure,n855_pure] <;> rfl
def n857 : Prim := .pair n854 n856
theorem n857_pure : n857.noAsk=true := by simp only [n857,Prim.noAsk,n854_pure,n856_pure] <;> rfl
def n858 : Prim := .comp n17 n857
theorem n858_pure : n858.noAsk=true := by simp only [n858,Prim.noAsk,n17_pure,n857_pure] <;> rfl
def n859 : Prim := .comp n14 n858
theorem n859_pure : n859.noAsk=true := by simp only [n859,Prim.noAsk,n14_pure,n858_pure] <;> rfl
def n860 : Prim := .pair n823 n214
theorem n860_pure : n860.noAsk=true := by simp only [n860,Prim.noAsk,n823_pure,n214_pure] <;> rfl
def n861 : Prim := .comp n85 n860
theorem n861_pure : n861.noAsk=true := by simp only [n861,Prim.noAsk,n85_pure,n860_pure] <;> rfl
def n862 : Prim := .comp n12 n859
theorem n862_pure : n862.noAsk=true := by simp only [n862,Prim.noAsk,n12_pure,n859_pure] <;> rfl
def n863 : Prim := .comp n12 n861
theorem n863_pure : n863.noAsk=true := by simp only [n863,Prim.noAsk,n12_pure,n861_pure] <;> rfl
def n864 : Prim := .pair n862 n863
theorem n864_pure : n864.noAsk=true := by simp only [n864,Prim.noAsk,n862_pure,n863_pure] <;> rfl
def n865 : Prim := .comp n22 n864
theorem n865_pure : n865.noAsk=true := by simp only [n865,Prim.noAsk,n22_pure,n864_pure] <;> rfl
def n866 : Prim := .comp n834 n2
def n867 : Prim := .prec n0 n866
def n868 : Prim := .comp n12 n865
theorem n868_pure : n868.noAsk=true := by simp only [n868,Prim.noAsk,n12_pure,n865_pure] <;> rfl
def n869 : Prim := .pair n5 n868
theorem n869_pure : n869.noAsk=true := by simp only [n869,Prim.noAsk,n5_pure,n868_pure] <;> rfl
def n870 : Prim := .comp n867 n869
def n871 : Prim := .comp n14 n865
theorem n871_pure : n871.noAsk=true := by simp only [n871,Prim.noAsk,n14_pure,n865_pure] <;> rfl
def n872 : Prim := .comp n12 n871
theorem n872_pure : n872.noAsk=true := by simp only [n872,Prim.noAsk,n12_pure,n871_pure] <;> rfl
def n873 : Prim := .pair n5 n872
theorem n873_pure : n873.noAsk=true := by simp only [n873,Prim.noAsk,n5_pure,n872_pure] <;> rfl
def n874 : Prim := .comp n799 n873
theorem n874_pure : n874.noAsk=true := by simp only [n874,Prim.noAsk,n799_pure,n873_pure] <;> rfl
def n875 : Prim := .pair n870 n874
def n876 : Prim := .comp n17 n875
def n877 : Prim := .comp n828 n2
def n878 : Prim := .prec n0 n877
def n879 : Prim := .comp n12 n852
theorem n879_pure : n879.noAsk=true := by simp only [n879,Prim.noAsk,n12_pure,n852_pure] <;> rfl
def n880 : Prim := .pair n5 n879
theorem n880_pure : n880.noAsk=true := by simp only [n880,Prim.noAsk,n5_pure,n879_pure] <;> rfl
def n881 : Prim := .comp n878 n880
def n882 : Prim := .comp n14 n852
theorem n882_pure : n882.noAsk=true := by simp only [n882,Prim.noAsk,n14_pure,n852_pure] <;> rfl
def n883 : Prim := .comp n876 n2
def n884 : Prim := .prec n0 n883
def n885 : Prim := .comp n12 n882
theorem n885_pure : n885.noAsk=true := by simp only [n885,Prim.noAsk,n12_pure,n882_pure] <;> rfl
def n886 : Prim := .pair n5 n885
theorem n886_pure : n886.noAsk=true := by simp only [n886,Prim.noAsk,n5_pure,n885_pure] <;> rfl
def n887 : Prim := .comp n884 n886
def n888 : Prim := .pair n881 n887
def n889 : Prim := .comp n17 n888
def n890 : Prim := .comp n213 n2
theorem n890_pure : n890.noAsk=true := by simp only [n890,Prim.noAsk,n213_pure,n2_pure] <;> rfl
def n891 : Prim := .comp n88 n890
theorem n891_pure : n891.noAsk=true := by simp only [n891,Prim.noAsk,n88_pure,n890_pure] <;> rfl
def n892 : Prim := .comp n12 n3
theorem n892_pure : n892.noAsk=true := by simp only [n892,Prim.noAsk,n12_pure,n3_pure] <;> rfl
def n893 : Prim := .comp n214 n2
theorem n893_pure : n893.noAsk=true := by simp only [n893,Prim.noAsk,n214_pure,n2_pure] <;> rfl
def n894 : Prim := .comp n822 n2
theorem n894_pure : n894.noAsk=true := by simp only [n894,Prim.noAsk,n822_pure,n2_pure] <;> rfl
def n895 : Prim := .pair n893 n894
theorem n895_pure : n895.noAsk=true := by simp only [n895,Prim.noAsk,n893_pure,n894_pure] <;> rfl
def n896 : Prim := .comp n58 n895
theorem n896_pure : n896.noAsk=true := by simp only [n896,Prim.noAsk,n58_pure,n895_pure] <;> rfl
def n897 : Prim := .comp n896 n2
theorem n897_pure : n897.noAsk=true := by simp only [n897,Prim.noAsk,n896_pure,n2_pure] <;> rfl
def n898 : Prim := .prec n0 n897
theorem n898_pure : n898.noAsk=true := by simp only [n898,Prim.noAsk,n0_pure,n897_pure] <;> rfl
def n899 : Prim := .comp n12 n892
theorem n899_pure : n899.noAsk=true := by simp only [n899,Prim.noAsk,n12_pure,n892_pure] <;> rfl
def n900 : Prim := .pair n5 n899
theorem n900_pure : n900.noAsk=true := by simp only [n900,Prim.noAsk,n5_pure,n899_pure] <;> rfl
def n901 : Prim := .comp n898 n900
theorem n901_pure : n901.noAsk=true := by simp only [n901,Prim.noAsk,n898_pure,n900_pure] <;> rfl
def n902 : Prim := .comp n14 n892
theorem n902_pure : n902.noAsk=true := by simp only [n902,Prim.noAsk,n14_pure,n892_pure] <;> rfl
def n903 : Prim := .comp n893 n2
theorem n903_pure : n903.noAsk=true := by simp only [n903,Prim.noAsk,n893_pure,n2_pure] <;> rfl
def n904 : Prim := .prec n0 n903
theorem n904_pure : n904.noAsk=true := by simp only [n904,Prim.noAsk,n0_pure,n903_pure] <;> rfl
def n905 : Prim := .comp n12 n902
theorem n905_pure : n905.noAsk=true := by simp only [n905,Prim.noAsk,n12_pure,n902_pure] <;> rfl
def n906 : Prim := .pair n5 n905
theorem n906_pure : n906.noAsk=true := by simp only [n906,Prim.noAsk,n5_pure,n905_pure] <;> rfl
def n907 : Prim := .comp n904 n906
theorem n907_pure : n907.noAsk=true := by simp only [n907,Prim.noAsk,n904_pure,n906_pure] <;> rfl
def n908 : Prim := .pair n901 n907
theorem n908_pure : n908.noAsk=true := by simp only [n908,Prim.noAsk,n901_pure,n907_pure] <;> rfl
def n909 : Prim := .comp n17 n908
theorem n909_pure : n909.noAsk=true := by simp only [n909,Prim.noAsk,n17_pure,n908_pure] <;> rfl
def n910 : Prim := .comp n818 n2
theorem n910_pure : n910.noAsk=true := by simp only [n910,Prim.noAsk,n818_pure,n2_pure] <;> rfl
def n911 : Prim := .comp n12 n910
theorem n911_pure : n911.noAsk=true := by simp only [n911,Prim.noAsk,n12_pure,n910_pure] <;> rfl
def n912 : Prim := .pair n911 n892
theorem n912_pure : n912.noAsk=true := by simp only [n912,Prim.noAsk,n911_pure,n892_pure] <;> rfl
def n913 : Prim := .comp n22 n912
theorem n913_pure : n913.noAsk=true := by simp only [n913,Prim.noAsk,n22_pure,n912_pure] <;> rfl
def n914 : Prim := .pair n909 n913
theorem n914_pure : n914.noAsk=true := by simp only [n914,Prim.noAsk,n909_pure,n913_pure] <;> rfl
def n915 : Prim := .pair n891 n914
theorem n915_pure : n915.noAsk=true := by simp only [n915,Prim.noAsk,n891_pure,n914_pure] <;> rfl
def n916 : Prim := .pair n5 n889
def n917 : Prim := .comp n915 n916
def n918 : Prim := .comp n12 n213
theorem n918_pure : n918.noAsk=true := by simp only [n918,Prim.noAsk,n12_pure,n213_pure] <;> rfl
def n919 : Prim := .comp n12 n818
theorem n919_pure : n919.noAsk=true := by simp only [n919,Prim.noAsk,n12_pure,n818_pure] <;> rfl
def n920 : Prim := .comp n12 n918
theorem n920_pure : n920.noAsk=true := by simp only [n920,Prim.noAsk,n12_pure,n918_pure] <;> rfl
def n921 : Prim := .pair n919 n920
theorem n921_pure : n921.noAsk=true := by simp only [n921,Prim.noAsk,n919_pure,n920_pure] <;> rfl
def n922 : Prim := .comp n22 n921
theorem n922_pure : n922.noAsk=true := by simp only [n922,Prim.noAsk,n22_pure,n921_pure] <;> rfl
def n923 : Prim := .comp n917 n2
def n924 : Prim := .prec n0 n923
def n925 : Prim := .comp n12 n922
theorem n925_pure : n925.noAsk=true := by simp only [n925,Prim.noAsk,n12_pure,n922_pure] <;> rfl
def n926 : Prim := .pair n5 n925
theorem n926_pure : n926.noAsk=true := by simp only [n926,Prim.noAsk,n5_pure,n925_pure] <;> rfl
def n927 : Prim := .comp n924 n926
def n928 : Prim := .comp n14 n922
theorem n928_pure : n928.noAsk=true := by simp only [n928,Prim.noAsk,n14_pure,n922_pure] <;> rfl
def n929 : Prim := .comp n12 n928
theorem n929_pure : n929.noAsk=true := by simp only [n929,Prim.noAsk,n12_pure,n928_pure] <;> rfl
def n930 : Prim := .pair n5 n929
theorem n930_pure : n930.noAsk=true := by simp only [n930,Prim.noAsk,n5_pure,n929_pure] <;> rfl
def n931 : Prim := .comp n193 n930
theorem n931_pure : n931.noAsk=true := by simp only [n931,Prim.noAsk,n193_pure,n930_pure] <;> rfl
def n932 : Prim := .pair n927 n931
def n933 : Prim := .comp n17 n932
def n934 : Prim := .pair n0 n6
theorem n934_pure : n934.noAsk=true := by simp only [n934,Prim.noAsk,n0_pure,n6_pure] <;> rfl
def n935 : Prim := .pair n15 n934
theorem n935_pure : n935.noAsk=true := by simp only [n935,Prim.noAsk,n15_pure,n934_pure] <;> rfl
def n936 : Prim := .comp n933 n20
def n937 : Prim := .prec n935 n936
def n938 : Prim := .pair n5 n16
theorem n938_pure : n938.noAsk=true := by simp only [n938,Prim.noAsk,n5_pure,n16_pure] <;> rfl
def n939 : Prim := .comp n937 n938
def n940 : Prim := .comp n14 n213
theorem n940_pure : n940.noAsk=true := by simp only [n940,Prim.noAsk,n14_pure,n213_pure] <;> rfl
def n941 : Prim := .pair n214 n816
theorem n941_pure : n941.noAsk=true := by simp only [n941,Prim.noAsk,n214_pure,n816_pure] <;> rfl
def n942 : Prim := .comp n41 n941
theorem n942_pure : n942.noAsk=true := by simp only [n942,Prim.noAsk,n41_pure,n941_pure] <;> rfl
def n943 : Prim := .comp n12 n940
theorem n943_pure : n943.noAsk=true := by simp only [n943,Prim.noAsk,n12_pure,n940_pure] <;> rfl
def n944 : Prim := .comp n12 n942
theorem n944_pure : n944.noAsk=true := by simp only [n944,Prim.noAsk,n12_pure,n942_pure] <;> rfl
def n945 : Prim := .pair n943 n944
theorem n945_pure : n945.noAsk=true := by simp only [n945,Prim.noAsk,n943_pure,n944_pure] <;> rfl
def n946 : Prim := .comp n22 n945
theorem n946_pure : n946.noAsk=true := by simp only [n946,Prim.noAsk,n22_pure,n945_pure] <;> rfl
def n947 : Prim := .comp n12 n946
theorem n947_pure : n947.noAsk=true := by simp only [n947,Prim.noAsk,n12_pure,n946_pure] <;> rfl
def n948 : Prim := .pair n919 n947
theorem n948_pure : n948.noAsk=true := by simp only [n948,Prim.noAsk,n919_pure,n947_pure] <;> rfl
def n949 : Prim := .comp n22 n948
theorem n949_pure : n949.noAsk=true := by simp only [n949,Prim.noAsk,n22_pure,n948_pure] <;> rfl
def n950 : Prim := .comp n14 n949
theorem n950_pure : n950.noAsk=true := by simp only [n950,Prim.noAsk,n14_pure,n949_pure] <;> rfl
def n951 : Prim := .pair n5 n939
def n952 : Prim := .comp n950 n951
def n953 : Prim := .comp n35 n822
theorem n953_pure : n953.noAsk=true := by simp only [n953,Prim.noAsk,n35_pure,n822_pure] <;> rfl
def n954 : Prim := .comp n1 n953
theorem n954_pure : n954.noAsk=true := by simp only [n954,Prim.noAsk,n1_pure,n953_pure] <;> rfl
def n955 : Prim := .comp n4 n954
def n956 : Prim := .pair n813 n830
theorem n956_pure : n956.noAsk=true := by simp only [n956,Prim.noAsk,n813_pure,n830_pure] <;> rfl
def n957 : Prim := .pair n94 n956
theorem n957_pure : n957.noAsk=true := by simp only [n957,Prim.noAsk,n94_pure,n956_pure] <;> rfl
def n958 : Prim := .comp n805 n957
def n959 : Prim := .comp n12 n958
def n960 : Prim := .comp n959 n2
def n961 : Prim := .prec n0 n960
def n962 : Prim := .comp n961 n869
def n963 : Prim := .pair n962 n874
def n964 : Prim := .comp n17 n963
def n965 : Prim := .comp n955 n2
def n966 : Prim := .prec n0 n965
def n967 : Prim := .comp n966 n880
def n968 : Prim := .comp n964 n2
def n969 : Prim := .prec n0 n968
def n970 : Prim := .comp n969 n886
def n971 : Prim := .pair n967 n970
def n972 : Prim := .comp n17 n971
def n973 : Prim := .pair n5 n972
def n974 : Prim := .comp n915 n973
def n975 : Prim := .comp n974 n2
def n976 : Prim := .prec n0 n975
def n977 : Prim := .comp n976 n926
def n978 : Prim := .pair n977 n931
def n979 : Prim := .comp n17 n978
def n980 : Prim := .comp n979 n20
def n981 : Prim := .prec n935 n980
def n982 : Prim := .comp n981 n938
def n983 : Prim := .pair n5 n982
def n984 : Prim := .comp n950 n983
def n985 : Prim := .comp n3 n192
theorem n985_pure : n985.noAsk=true := by simp only [n985,Prim.noAsk,n3_pure,n192_pure] <;> rfl
def n986 : Prim := .pair n94 n817
theorem n986_pure : n986.noAsk=true := by simp only [n986,Prim.noAsk,n94_pure,n817_pure] <;> rfl
def n987 : Prim := .pair n985 n3
theorem n987_pure : n987.noAsk=true := by simp only [n987,Prim.noAsk,n985_pure,n3_pure] <;> rfl
def n988 : Prim := .pair n46 n987
theorem n988_pure : n988.noAsk=true := by simp only [n988,Prim.noAsk,n46_pure,n987_pure] <;> rfl
def n989 : Prim := .pair n986 n988
theorem n989_pure : n989.noAsk=true := by simp only [n989,Prim.noAsk,n986_pure,n988_pure] <;> rfl
def n990 : Prim := .comp n805 n989
def n991 : Prim := .comp n12 n990
def n992 : Prim := .comp n14 n991
def n993 : Prim := .comp n88 n15
theorem n993_pure : n993.noAsk=true := by simp only [n993,Prim.noAsk,n88_pure,n15_pure] <;> rfl
def n994 : Prim := .prec n5 n993
theorem n994_pure : n994.noAsk=true := by simp only [n994,Prim.noAsk,n5_pure,n993_pure] <;> rfl
def n995 : Prim := .comp n87 n994
theorem n995_pure : n995.noAsk=true := by simp only [n995,Prim.noAsk,n87_pure,n994_pure] <;> rfl
def n996 : Prim := .comp n1 n7
theorem n996_pure : n996.noAsk=true := by simp only [n996,Prim.noAsk,n1_pure,n7_pure] <;> rfl
def n997 : Prim := .comp n2 n996
theorem n997_pure : n997.noAsk=true := by simp only [n997,Prim.noAsk,n2_pure,n996_pure] <;> rfl
def n998 : Prim := .comp n3 n996
theorem n998_pure : n998.noAsk=true := by simp only [n998,Prim.noAsk,n3_pure,n996_pure] <;> rfl
def n999 : Prim := .pair n7 n997
theorem n999_pure : n999.noAsk=true := by simp only [n999,Prim.noAsk,n7_pure,n997_pure] <;> rfl
def n1000 : Prim := .comp n19 n999
theorem n1000_pure : n1000.noAsk=true := by simp only [n1000,Prim.noAsk,n19_pure,n999_pure] <;> rfl
def n1001 : Prim := .pair n15 n1000
theorem n1001_pure : n1001.noAsk=true := by simp only [n1001,Prim.noAsk,n15_pure,n1000_pure] <;> rfl
def n1002 : Prim := .comp n995 n1001
theorem n1002_pure : n1002.noAsk=true := by simp only [n1002,Prim.noAsk,n995_pure,n1001_pure] <;> rfl
def n1003 : Prim := .pair n7 n998
theorem n1003_pure : n1003.noAsk=true := by simp only [n1003,Prim.noAsk,n7_pure,n998_pure] <;> rfl
def n1004 : Prim := .comp n19 n1003
theorem n1004_pure : n1004.noAsk=true := by simp only [n1004,Prim.noAsk,n19_pure,n1003_pure] <;> rfl
def n1005 : Prim := .pair n15 n1004
theorem n1005_pure : n1005.noAsk=true := by simp only [n1005,Prim.noAsk,n15_pure,n1004_pure] <;> rfl
def n1006 : Prim := .comp n995 n1005
theorem n1006_pure : n1006.noAsk=true := by simp only [n1006,Prim.noAsk,n995_pure,n1005_pure] <;> rfl
def n1007 : Prim := .pair n996 n6
theorem n1007_pure : n1007.noAsk=true := by simp only [n1007,Prim.noAsk,n996_pure,n6_pure] <;> rfl
def n1008 : Prim := .comp n19 n1007
theorem n1008_pure : n1008.noAsk=true := by simp only [n1008,Prim.noAsk,n19_pure,n1007_pure] <;> rfl
def n1009 : Prim := .pair n6 n996
theorem n1009_pure : n1009.noAsk=true := by simp only [n1009,Prim.noAsk,n6_pure,n996_pure] <;> rfl
def n1010 : Prim := .comp n19 n1009
theorem n1010_pure : n1010.noAsk=true := by simp only [n1010,Prim.noAsk,n19_pure,n1009_pure] <;> rfl
def n1011 : Prim := .pair n1008 n1010
theorem n1011_pure : n1011.noAsk=true := by simp only [n1011,Prim.noAsk,n1008_pure,n1010_pure] <;> rfl
def n1012 : Prim := .comp n17 n1011
theorem n1012_pure : n1012.noAsk=true := by simp only [n1012,Prim.noAsk,n17_pure,n1011_pure] <;> rfl
def n1013 : Prim := .comp n14 n1012
theorem n1013_pure : n1013.noAsk=true := by simp only [n1013,Prim.noAsk,n14_pure,n1012_pure] <;> rfl
def n1014 : Prim := .pair n322 n6
theorem n1014_pure : n1014.noAsk=true := by simp only [n1014,Prim.noAsk,n322_pure,n6_pure] <;> rfl
def n1015 : Prim := .pair n114 n1014
theorem n1015_pure : n1015.noAsk=true := by simp only [n1015,Prim.noAsk,n114_pure,n1014_pure] <;> rfl
def n1016 : Prim := .pair n1002 n1006
theorem n1016_pure : n1016.noAsk=true := by simp only [n1016,Prim.noAsk,n1002_pure,n1006_pure] <;> rfl
def n1017 : Prim := .pair n110 n1016
theorem n1017_pure : n1017.noAsk=true := by simp only [n1017,Prim.noAsk,n110_pure,n1016_pure] <;> rfl
def n1018 : Prim := .comp n1 n1017
theorem n1018_pure : n1018.noAsk=true := by simp only [n1018,Prim.noAsk,n1_pure,n1017_pure] <;> rfl
def n1019 : Prim := .comp n1015 n2
theorem n1019_pure : n1019.noAsk=true := by simp only [n1019,Prim.noAsk,n1015_pure,n2_pure] <;> rfl
def n1020 : Prim := .prec n0 n1019
theorem n1020_pure : n1020.noAsk=true := by simp only [n1020,Prim.noAsk,n0_pure,n1019_pure] <;> rfl
def n1021 : Prim := .comp n12 n1013
theorem n1021_pure : n1021.noAsk=true := by simp only [n1021,Prim.noAsk,n12_pure,n1013_pure] <;> rfl
def n1022 : Prim := .pair n5 n1021
theorem n1022_pure : n1022.noAsk=true := by simp only [n1022,Prim.noAsk,n5_pure,n1021_pure] <;> rfl
def n1023 : Prim := .comp n1020 n1022
theorem n1023_pure : n1023.noAsk=true := by simp only [n1023,Prim.noAsk,n1020_pure,n1022_pure] <;> rfl
def n1024 : Prim := .comp n14 n1013
theorem n1024_pure : n1024.noAsk=true := by simp only [n1024,Prim.noAsk,n14_pure,n1013_pure] <;> rfl
def n1025 : Prim := .comp n1018 n2
theorem n1025_pure : n1025.noAsk=true := by simp only [n1025,Prim.noAsk,n1018_pure,n2_pure] <;> rfl
def n1026 : Prim := .prec n0 n1025
theorem n1026_pure : n1026.noAsk=true := by simp only [n1026,Prim.noAsk,n0_pure,n1025_pure] <;> rfl
def n1027 : Prim := .comp n12 n1024
theorem n1027_pure : n1027.noAsk=true := by simp only [n1027,Prim.noAsk,n12_pure,n1024_pure] <;> rfl
def n1028 : Prim := .pair n5 n1027
theorem n1028_pure : n1028.noAsk=true := by simp only [n1028,Prim.noAsk,n5_pure,n1027_pure] <;> rfl
def n1029 : Prim := .comp n1026 n1028
theorem n1029_pure : n1029.noAsk=true := by simp only [n1029,Prim.noAsk,n1026_pure,n1028_pure] <;> rfl
def n1030 : Prim := .pair n1023 n1029
theorem n1030_pure : n1030.noAsk=true := by simp only [n1030,Prim.noAsk,n1023_pure,n1029_pure] <;> rfl
def n1031 : Prim := .comp n17 n1030
theorem n1031_pure : n1031.noAsk=true := by simp only [n1031,Prim.noAsk,n17_pure,n1030_pure] <;> rfl
def n1032 : Prim := .pair n1031 n15
theorem n1032_pure : n1032.noAsk=true := by simp only [n1032,Prim.noAsk,n1031_pure,n15_pure] <;> rfl
def n1033 : Prim := .comp n1 n1032
theorem n1033_pure : n1033.noAsk=true := by simp only [n1033,Prim.noAsk,n1_pure,n1032_pure] <;> rfl
def n1034 : Prim := .comp n1 n94
theorem n1034_pure : n1034.noAsk=true := by simp only [n1034,Prim.noAsk,n1_pure,n94_pure] <;> rfl
def n1035 : Prim := .prec n1034 n1033
theorem n1035_pure : n1035.noAsk=true := by simp only [n1035,Prim.noAsk,n1034_pure,n1033_pure] <;> rfl
def n1036 : Prim := .comp n1035 n9
theorem n1036_pure : n1036.noAsk=true := by simp only [n1036,Prim.noAsk,n1035_pure,n9_pure] <;> rfl
def n1037 : Prim := .comp n87 n1036
theorem n1037_pure : n1037.noAsk=true := by simp only [n1037,Prim.noAsk,n87_pure,n1036_pure] <;> rfl
def n1038 : Prim := .comp n1 n25
theorem n1038_pure : n1038.noAsk=true := by simp only [n1038,Prim.noAsk,n1_pure,n25_pure] <;> rfl
def n1039 : Prim := .pair n1034 n1038
theorem n1039_pure : n1039.noAsk=true := by simp only [n1039,Prim.noAsk,n1034_pure,n1038_pure] <;> rfl
def n1040 : Prim := .pair n379 n1039
theorem n1040_pure : n1040.noAsk=true := by simp only [n1040,Prim.noAsk,n379_pure,n1039_pure] <;> rfl
def n1041 : Prim := .comp n1 n1040
theorem n1041_pure : n1041.noAsk=true := by simp only [n1041,Prim.noAsk,n1_pure,n1040_pure] <;> rfl
def n1042 : Prim := .pair n1041 n1038
theorem n1042_pure : n1042.noAsk=true := by simp only [n1042,Prim.noAsk,n1041_pure,n1038_pure] <;> rfl
def n1043 : Prim := .pair n114 n1042
theorem n1043_pure : n1043.noAsk=true := by simp only [n1043,Prim.noAsk,n114_pure,n1042_pure] <;> rfl
def n1044 : Prim := .comp n1 n1043
theorem n1044_pure : n1044.noAsk=true := by simp only [n1044,Prim.noAsk,n1_pure,n1043_pure] <;> rfl
def n1045 : Prim := .comp n1 n379
theorem n1045_pure : n1045.noAsk=true := by simp only [n1045,Prim.noAsk,n1_pure,n379_pure] <;> rfl
def n1046 : Prim := .pair n322 n0
theorem n1046_pure : n1046.noAsk=true := by simp only [n1046,Prim.noAsk,n322_pure,n0_pure] <;> rfl
def n1047 : Prim := .comp n1 n1046
theorem n1047_pure : n1047.noAsk=true := by simp only [n1047,Prim.noAsk,n1_pure,n1046_pure] <;> rfl
def n1048 : Prim := .pair n1045 n1047
theorem n1048_pure : n1048.noAsk=true := by simp only [n1048,Prim.noAsk,n1045_pure,n1047_pure] <;> rfl
def n1049 : Prim := .pair n110 n1048
theorem n1049_pure : n1049.noAsk=true := by simp only [n1049,Prim.noAsk,n110_pure,n1048_pure] <;> rfl
def n1050 : Prim := .comp n1 n1049
theorem n1050_pure : n1050.noAsk=true := by simp only [n1050,Prim.noAsk,n1_pure,n1049_pure] <;> rfl
def n1051 : Prim := .pair n1038 n1050
theorem n1051_pure : n1051.noAsk=true := by simp only [n1051,Prim.noAsk,n1038_pure,n1050_pure] <;> rfl
def n1052 : Prim := .pair n110 n1051
theorem n1052_pure : n1052.noAsk=true := by simp only [n1052,Prim.noAsk,n110_pure,n1051_pure] <;> rfl
def n1053 : Prim := .comp n1 n1052
theorem n1053_pure : n1053.noAsk=true := by simp only [n1053,Prim.noAsk,n1_pure,n1052_pure] <;> rfl
def n1054 : Prim := .pair n1044 n1053
theorem n1054_pure : n1054.noAsk=true := by simp only [n1054,Prim.noAsk,n1044_pure,n1053_pure] <;> rfl
def n1055 : Prim := .pair n379 n1054
theorem n1055_pure : n1055.noAsk=true := by simp only [n1055,Prim.noAsk,n379_pure,n1054_pure] <;> rfl
def n1056 : Prim := .comp n1 n1055
theorem n1056_pure : n1056.noAsk=true := by simp only [n1056,Prim.noAsk,n1_pure,n1055_pure] <;> rfl
def n1057 : Prim := .pair n1047 n1047
theorem n1057_pure : n1057.noAsk=true := by simp only [n1057,Prim.noAsk,n1047_pure,n1047_pure] <;> rfl
def n1058 : Prim := .pair n379 n1057
theorem n1058_pure : n1058.noAsk=true := by simp only [n1058,Prim.noAsk,n379_pure,n1057_pure] <;> rfl
def n1059 : Prim := .comp n1 n1058
theorem n1059_pure : n1059.noAsk=true := by simp only [n1059,Prim.noAsk,n1_pure,n1058_pure] <;> rfl
def n1060 : Prim := .pair n1034 n1059
theorem n1060_pure : n1060.noAsk=true := by simp only [n1060,Prim.noAsk,n1034_pure,n1059_pure] <;> rfl
def n1061 : Prim := .pair n379 n1060
theorem n1061_pure : n1061.noAsk=true := by simp only [n1061,Prim.noAsk,n379_pure,n1060_pure] <;> rfl
def n1062 : Prim := .comp n1 n1061
theorem n1062_pure : n1062.noAsk=true := by simp only [n1062,Prim.noAsk,n1_pure,n1061_pure] <;> rfl
def n1063 : Prim := .pair n1050 n1062
theorem n1063_pure : n1063.noAsk=true := by simp only [n1063,Prim.noAsk,n1050_pure,n1062_pure] <;> rfl
def n1064 : Prim := .pair n114 n1063
theorem n1064_pure : n1064.noAsk=true := by simp only [n1064,Prim.noAsk,n114_pure,n1063_pure] <;> rfl
def n1065 : Prim := .comp n1 n1064
theorem n1065_pure : n1065.noAsk=true := by simp only [n1065,Prim.noAsk,n1_pure,n1064_pure] <;> rfl
def n1066 : Prim := .pair n1045 n1059
theorem n1066_pure : n1066.noAsk=true := by simp only [n1066,Prim.noAsk,n1045_pure,n1059_pure] <;> rfl
def n1067 : Prim := .pair n110 n1066
theorem n1067_pure : n1067.noAsk=true := by simp only [n1067,Prim.noAsk,n110_pure,n1066_pure] <;> rfl
def n1068 : Prim := .comp n1 n1067
theorem n1068_pure : n1068.noAsk=true := by simp only [n1068,Prim.noAsk,n1_pure,n1067_pure] <;> rfl
def n1069 : Prim := .pair n1065 n1068
theorem n1069_pure : n1069.noAsk=true := by simp only [n1069,Prim.noAsk,n1065_pure,n1068_pure] <;> rfl
def n1070 : Prim := .pair n379 n1069
theorem n1070_pure : n1070.noAsk=true := by simp only [n1070,Prim.noAsk,n379_pure,n1069_pure] <;> rfl
def n1071 : Prim := .comp n1 n1070
theorem n1071_pure : n1071.noAsk=true := by simp only [n1071,Prim.noAsk,n1_pure,n1070_pure] <;> rfl
def n1072 : Prim := .pair n1038 n1071
theorem n1072_pure : n1072.noAsk=true := by simp only [n1072,Prim.noAsk,n1038_pure,n1071_pure] <;> rfl
def n1073 : Prim := .pair n114 n1072
theorem n1073_pure : n1073.noAsk=true := by simp only [n1073,Prim.noAsk,n114_pure,n1072_pure] <;> rfl
def n1074 : Prim := .comp n1 n1073
theorem n1074_pure : n1074.noAsk=true := by simp only [n1074,Prim.noAsk,n1_pure,n1073_pure] <;> rfl
def n1075 : Prim := .pair n1038 n1041
theorem n1075_pure : n1075.noAsk=true := by simp only [n1075,Prim.noAsk,n1038_pure,n1041_pure] <;> rfl
def n1076 : Prim := .pair n114 n1075
theorem n1076_pure : n1076.noAsk=true := by simp only [n1076,Prim.noAsk,n114_pure,n1075_pure] <;> rfl
def n1077 : Prim := .comp n1 n1076
theorem n1077_pure : n1077.noAsk=true := by simp only [n1077,Prim.noAsk,n1_pure,n1076_pure] <;> rfl
def n1078 : Prim := .pair n1077 n1053
theorem n1078_pure : n1078.noAsk=true := by simp only [n1078,Prim.noAsk,n1077_pure,n1053_pure] <;> rfl
def n1079 : Prim := .pair n379 n1078
theorem n1079_pure : n1079.noAsk=true := by simp only [n1079,Prim.noAsk,n379_pure,n1078_pure] <;> rfl
def n1080 : Prim := .comp n1 n1079
theorem n1080_pure : n1080.noAsk=true := by simp only [n1080,Prim.noAsk,n1_pure,n1079_pure] <;> rfl
def n1081 : Prim := .pair n1047 n1050
theorem n1081_pure : n1081.noAsk=true := by simp only [n1081,Prim.noAsk,n1047_pure,n1050_pure] <;> rfl
def n1082 : Prim := .pair n379 n1081
theorem n1082_pure : n1082.noAsk=true := by simp only [n1082,Prim.noAsk,n379_pure,n1081_pure] <;> rfl
def n1083 : Prim := .comp n1 n1082
theorem n1083_pure : n1083.noAsk=true := by simp only [n1083,Prim.noAsk,n1_pure,n1082_pure] <;> rfl
def n1084 : Prim := .pair n1047 n1083
theorem n1084_pure : n1084.noAsk=true := by simp only [n1084,Prim.noAsk,n1047_pure,n1083_pure] <;> rfl
def n1085 : Prim := .pair n379 n1084
theorem n1085_pure : n1085.noAsk=true := by simp only [n1085,Prim.noAsk,n379_pure,n1084_pure] <;> rfl
def n1086 : Prim := .comp n1 n1085
theorem n1086_pure : n1086.noAsk=true := by simp only [n1086,Prim.noAsk,n1_pure,n1085_pure] <;> rfl
def n1087 : Prim := .pair n1086 n1047
theorem n1087_pure : n1087.noAsk=true := by simp only [n1087,Prim.noAsk,n1086_pure,n1047_pure] <;> rfl
def n1088 : Prim := .pair n379 n1087
theorem n1088_pure : n1088.noAsk=true := by simp only [n1088,Prim.noAsk,n379_pure,n1087_pure] <;> rfl
def n1089 : Prim := .comp n1 n1088
theorem n1089_pure : n1089.noAsk=true := by simp only [n1089,Prim.noAsk,n1_pure,n1088_pure] <;> rfl
def n1090 : Prim := .pair n1080 n1089
theorem n1090_pure : n1090.noAsk=true := by simp only [n1090,Prim.noAsk,n1080_pure,n1089_pure] <;> rfl
def n1091 : Prim := .pair n379 n1090
theorem n1091_pure : n1091.noAsk=true := by simp only [n1091,Prim.noAsk,n379_pure,n1090_pure] <;> rfl
def n1092 : Prim := .comp n1 n1091
theorem n1092_pure : n1092.noAsk=true := by simp only [n1092,Prim.noAsk,n1_pure,n1091_pure] <;> rfl
def n1093 : Prim := .pair n1045 n1050
theorem n1093_pure : n1093.noAsk=true := by simp only [n1093,Prim.noAsk,n1045_pure,n1050_pure] <;> rfl
def n1094 : Prim := .pair n379 n1093
theorem n1094_pure : n1094.noAsk=true := by simp only [n1094,Prim.noAsk,n379_pure,n1093_pure] <;> rfl
def n1095 : Prim := .comp n1 n1094
theorem n1095_pure : n1095.noAsk=true := by simp only [n1095,Prim.noAsk,n1_pure,n1094_pure] <;> rfl
def n1096 : Prim := .pair n1095 n1047
theorem n1096_pure : n1096.noAsk=true := by simp only [n1096,Prim.noAsk,n1095_pure,n1047_pure] <;> rfl
def n1097 : Prim := .pair n379 n1096
theorem n1097_pure : n1097.noAsk=true := by simp only [n1097,Prim.noAsk,n379_pure,n1096_pure] <;> rfl
def n1098 : Prim := .comp n1 n1097
theorem n1098_pure : n1098.noAsk=true := by simp only [n1098,Prim.noAsk,n1_pure,n1097_pure] <;> rfl
def n1099 : Prim := .pair n1056 n1098
theorem n1099_pure : n1099.noAsk=true := by simp only [n1099,Prim.noAsk,n1056_pure,n1098_pure] <;> rfl
def n1100 : Prim := .pair n379 n1099
theorem n1100_pure : n1100.noAsk=true := by simp only [n1100,Prim.noAsk,n379_pure,n1099_pure] <;> rfl
def n1101 : Prim := .comp n1 n1100
theorem n1101_pure : n1101.noAsk=true := by simp only [n1101,Prim.noAsk,n1_pure,n1100_pure] <;> rfl
def n1102 : Prim := .pair n1080 n1101
theorem n1102_pure : n1102.noAsk=true := by simp only [n1102,Prim.noAsk,n1080_pure,n1101_pure] <;> rfl
def n1103 : Prim := .pair n379 n1102
theorem n1103_pure : n1103.noAsk=true := by simp only [n1103,Prim.noAsk,n379_pure,n1102_pure] <;> rfl
def n1104 : Prim := .comp n1 n1103
theorem n1104_pure : n1104.noAsk=true := by simp only [n1104,Prim.noAsk,n1_pure,n1103_pure] <;> rfl
def n1105 : Prim := .pair n1038 n1038
theorem n1105_pure : n1105.noAsk=true := by simp only [n1105,Prim.noAsk,n1038_pure,n1038_pure] <;> rfl
def n1106 : Prim := .pair n110 n1105
theorem n1106_pure : n1106.noAsk=true := by simp only [n1106,Prim.noAsk,n110_pure,n1105_pure] <;> rfl
def n1107 : Prim := .comp n1 n1106
theorem n1107_pure : n1107.noAsk=true := by simp only [n1107,Prim.noAsk,n1_pure,n1106_pure] <;> rfl
def n1108 : Prim := .pair n379 n1066
theorem n1108_pure : n1108.noAsk=true := by simp only [n1108,Prim.noAsk,n379_pure,n1066_pure] <;> rfl
def n1109 : Prim := .comp n1 n1108
theorem n1109_pure : n1109.noAsk=true := by simp only [n1109,Prim.noAsk,n1_pure,n1108_pure] <;> rfl
def n1110 : Prim := .pair n1047 n1059
theorem n1110_pure : n1110.noAsk=true := by simp only [n1110,Prim.noAsk,n1047_pure,n1059_pure] <;> rfl
def n1111 : Prim := .pair n379 n1110
theorem n1111_pure : n1111.noAsk=true := by simp only [n1111,Prim.noAsk,n379_pure,n1110_pure] <;> rfl
def n1112 : Prim := .comp n1 n1111
theorem n1112_pure : n1112.noAsk=true := by simp only [n1112,Prim.noAsk,n1_pure,n1111_pure] <;> rfl
def n1113 : Prim := .pair n1109 n1112
theorem n1113_pure : n1113.noAsk=true := by simp only [n1113,Prim.noAsk,n1109_pure,n1112_pure] <;> rfl
def n1114 : Prim := .pair n110 n1113
theorem n1114_pure : n1114.noAsk=true := by simp only [n1114,Prim.noAsk,n110_pure,n1113_pure] <;> rfl
def n1115 : Prim := .comp n1 n1114
theorem n1115_pure : n1115.noAsk=true := by simp only [n1115,Prim.noAsk,n1_pure,n1114_pure] <;> rfl
def n1116 : Prim := .pair n1065 n1115
theorem n1116_pure : n1116.noAsk=true := by simp only [n1116,Prim.noAsk,n1065_pure,n1115_pure] <;> rfl
def n1117 : Prim := .pair n379 n1116
theorem n1117_pure : n1117.noAsk=true := by simp only [n1117,Prim.noAsk,n379_pure,n1116_pure] <;> rfl
def n1118 : Prim := .comp n1 n1117
theorem n1118_pure : n1118.noAsk=true := by simp only [n1118,Prim.noAsk,n1_pure,n1117_pure] <;> rfl
def n1119 : Prim := .pair n1056 n1112
theorem n1119_pure : n1119.noAsk=true := by simp only [n1119,Prim.noAsk,n1056_pure,n1112_pure] <;> rfl
def n1120 : Prim := .pair n379 n1119
theorem n1120_pure : n1120.noAsk=true := by simp only [n1120,Prim.noAsk,n379_pure,n1119_pure] <;> rfl
def n1121 : Prim := .comp n1 n1120
theorem n1121_pure : n1121.noAsk=true := by simp only [n1121,Prim.noAsk,n1_pure,n1120_pure] <;> rfl
def n1122 : Prim := .pair n1118 n1121
theorem n1122_pure : n1122.noAsk=true := by simp only [n1122,Prim.noAsk,n1118_pure,n1121_pure] <;> rfl
def n1123 : Prim := .pair n110 n1122
theorem n1123_pure : n1123.noAsk=true := by simp only [n1123,Prim.noAsk,n110_pure,n1122_pure] <;> rfl
def n1124 : Prim := .comp n1 n1123
theorem n1124_pure : n1124.noAsk=true := by simp only [n1124,Prim.noAsk,n1_pure,n1123_pure] <;> rfl
def n1125 : Prim := .pair n1107 n1124
theorem n1125_pure : n1125.noAsk=true := by simp only [n1125,Prim.noAsk,n1107_pure,n1124_pure] <;> rfl
def n1126 : Prim := .pair n114 n1125
theorem n1126_pure : n1126.noAsk=true := by simp only [n1126,Prim.noAsk,n114_pure,n1125_pure] <;> rfl
def n1127 : Prim := .comp n1 n1126
theorem n1127_pure : n1127.noAsk=true := by simp only [n1127,Prim.noAsk,n1_pure,n1126_pure] <;> rfl
def n1128 : Prim := .pair n1127 n1053
theorem n1128_pure : n1128.noAsk=true := by simp only [n1128,Prim.noAsk,n1127_pure,n1053_pure] <;> rfl
def n1129 : Prim := .pair n379 n1128
theorem n1129_pure : n1129.noAsk=true := by simp only [n1129,Prim.noAsk,n379_pure,n1128_pure] <;> rfl
def n1130 : Prim := .comp n1 n1129
theorem n1130_pure : n1130.noAsk=true := by simp only [n1130,Prim.noAsk,n1_pure,n1129_pure] <;> rfl
def n1131 : Prim := .pair n1047 n1130
theorem n1131_pure : n1131.noAsk=true := by simp only [n1131,Prim.noAsk,n1047_pure,n1130_pure] <;> rfl
def n1132 : Prim := .pair n379 n1131
theorem n1132_pure : n1132.noAsk=true := by simp only [n1132,Prim.noAsk,n379_pure,n1131_pure] <;> rfl
def n1133 : Prim := .comp n1 n1132
theorem n1133_pure : n1133.noAsk=true := by simp only [n1133,Prim.noAsk,n1_pure,n1132_pure] <;> rfl
def n1134 : Prim := .pair n1045 n1130
theorem n1134_pure : n1134.noAsk=true := by simp only [n1134,Prim.noAsk,n1045_pure,n1130_pure] <;> rfl
def n1135 : Prim := .pair n379 n1134
theorem n1135_pure : n1135.noAsk=true := by simp only [n1135,Prim.noAsk,n379_pure,n1134_pure] <;> rfl
def n1136 : Prim := .comp n1 n1135
theorem n1136_pure : n1136.noAsk=true := by simp only [n1136,Prim.noAsk,n1_pure,n1135_pure] <;> rfl
def n1137 : Prim := .pair n1136 n1059
theorem n1137_pure : n1137.noAsk=true := by simp only [n1137,Prim.noAsk,n1136_pure,n1059_pure] <;> rfl
def n1138 : Prim := .pair n379 n1137
theorem n1138_pure : n1138.noAsk=true := by simp only [n1138,Prim.noAsk,n379_pure,n1137_pure] <;> rfl
def n1139 : Prim := .comp n1 n1138
theorem n1139_pure : n1139.noAsk=true := by simp only [n1139,Prim.noAsk,n1_pure,n1138_pure] <;> rfl
def n1140 : Prim := .pair n1050 n1139
theorem n1140_pure : n1140.noAsk=true := by simp only [n1140,Prim.noAsk,n1050_pure,n1139_pure] <;> rfl
def n1141 : Prim := .pair n114 n1140
theorem n1141_pure : n1141.noAsk=true := by simp only [n1141,Prim.noAsk,n114_pure,n1140_pure] <;> rfl
def n1142 : Prim := .comp n1 n1141
theorem n1142_pure : n1142.noAsk=true := by simp only [n1142,Prim.noAsk,n1_pure,n1141_pure] <;> rfl
def n1143 : Prim := .pair n1133 n1142
theorem n1143_pure : n1143.noAsk=true := by simp only [n1143,Prim.noAsk,n1133_pure,n1142_pure] <;> rfl
def n1144 : Prim := .pair n379 n1143
theorem n1144_pure : n1144.noAsk=true := by simp only [n1144,Prim.noAsk,n379_pure,n1143_pure] <;> rfl
def n1145 : Prim := .comp n1 n1144
theorem n1145_pure : n1145.noAsk=true := by simp only [n1145,Prim.noAsk,n1_pure,n1144_pure] <;> rfl
def n1146 : Prim := .pair n1045 n1083
theorem n1146_pure : n1146.noAsk=true := by simp only [n1146,Prim.noAsk,n1045_pure,n1083_pure] <;> rfl
def n1147 : Prim := .pair n379 n1146
theorem n1147_pure : n1147.noAsk=true := by simp only [n1147,Prim.noAsk,n379_pure,n1146_pure] <;> rfl
def n1148 : Prim := .comp n1 n1147
theorem n1148_pure : n1148.noAsk=true := by simp only [n1148,Prim.noAsk,n1_pure,n1147_pure] <;> rfl
def n1149 : Prim := .pair n1148 n1047
theorem n1149_pure : n1149.noAsk=true := by simp only [n1149,Prim.noAsk,n1148_pure,n1047_pure] <;> rfl
def n1150 : Prim := .pair n379 n1149
theorem n1150_pure : n1150.noAsk=true := by simp only [n1150,Prim.noAsk,n379_pure,n1149_pure] <;> rfl
def n1151 : Prim := .comp n1 n1150
theorem n1151_pure : n1151.noAsk=true := by simp only [n1151,Prim.noAsk,n1_pure,n1150_pure] <;> rfl
def n1152 : Prim := .pair n1045 n1045
theorem n1152_pure : n1152.noAsk=true := by simp only [n1152,Prim.noAsk,n1045_pure,n1045_pure] <;> rfl
def n1153 : Prim := .pair n379 n1152
theorem n1153_pure : n1153.noAsk=true := by simp only [n1153,Prim.noAsk,n379_pure,n1152_pure] <;> rfl
def n1154 : Prim := .comp n1 n1153
theorem n1154_pure : n1154.noAsk=true := by simp only [n1154,Prim.noAsk,n1_pure,n1153_pure] <;> rfl
def n1155 : Prim := .pair n1047 n1154
theorem n1155_pure : n1155.noAsk=true := by simp only [n1155,Prim.noAsk,n1047_pure,n1154_pure] <;> rfl
def n1156 : Prim := .pair n379 n1155
theorem n1156_pure : n1156.noAsk=true := by simp only [n1156,Prim.noAsk,n379_pure,n1155_pure] <;> rfl
def n1157 : Prim := .comp n1 n1156
theorem n1157_pure : n1157.noAsk=true := by simp only [n1157,Prim.noAsk,n1_pure,n1156_pure] <;> rfl
def n1158 : Prim := .pair n1151 n1157
theorem n1158_pure : n1158.noAsk=true := by simp only [n1158,Prim.noAsk,n1151_pure,n1157_pure] <;> rfl
def n1159 : Prim := .pair n110 n1158
theorem n1159_pure : n1159.noAsk=true := by simp only [n1159,Prim.noAsk,n110_pure,n1158_pure] <;> rfl
def n1160 : Prim := .comp n1 n1159
theorem n1160_pure : n1160.noAsk=true := by simp only [n1160,Prim.noAsk,n1_pure,n1159_pure] <;> rfl
def n1161 : Prim := .pair n1145 n1160
theorem n1161_pure : n1161.noAsk=true := by simp only [n1161,Prim.noAsk,n1145_pure,n1160_pure] <;> rfl
def n1162 : Prim := .pair n379 n1161
theorem n1162_pure : n1162.noAsk=true := by simp only [n1162,Prim.noAsk,n379_pure,n1161_pure] <;> rfl
def n1163 : Prim := .comp n1 n1162
theorem n1163_pure : n1163.noAsk=true := by simp only [n1163,Prim.noAsk,n1_pure,n1162_pure] <;> rfl
def n1164 : Prim := .pair n1080 n1163
theorem n1164_pure : n1164.noAsk=true := by simp only [n1164,Prim.noAsk,n1080_pure,n1163_pure] <;> rfl
def n1165 : Prim := .pair n379 n1164
theorem n1165_pure : n1165.noAsk=true := by simp only [n1165,Prim.noAsk,n379_pure,n1164_pure] <;> rfl
def n1166 : Prim := .comp n1 n1165
theorem n1166_pure : n1166.noAsk=true := by simp only [n1166,Prim.noAsk,n1_pure,n1165_pure] <;> rfl
def n1167 : Prim := .pair n1104 n1166
theorem n1167_pure : n1167.noAsk=true := by simp only [n1167,Prim.noAsk,n1104_pure,n1166_pure] <;> rfl
def n1168 : Prim := .pair n110 n1167
theorem n1168_pure : n1168.noAsk=true := by simp only [n1168,Prim.noAsk,n110_pure,n1167_pure] <;> rfl
def n1169 : Prim := .comp n1 n1168
theorem n1169_pure : n1169.noAsk=true := by simp only [n1169,Prim.noAsk,n1_pure,n1168_pure] <;> rfl
def n1170 : Prim := .pair n1074 n1169
theorem n1170_pure : n1170.noAsk=true := by simp only [n1170,Prim.noAsk,n1074_pure,n1169_pure] <;> rfl
def n1171 : Prim := .pair n379 n1170
theorem n1171_pure : n1171.noAsk=true := by simp only [n1171,Prim.noAsk,n379_pure,n1170_pure] <;> rfl
def n1172 : Prim := .comp n1 n1171
theorem n1172_pure : n1172.noAsk=true := by simp only [n1172,Prim.noAsk,n1_pure,n1171_pure] <;> rfl
def n1173 : Prim := .pair n1080 n1172
theorem n1173_pure : n1173.noAsk=true := by simp only [n1173,Prim.noAsk,n1080_pure,n1172_pure] <;> rfl
def n1174 : Prim := .pair n379 n1173
theorem n1174_pure : n1174.noAsk=true := by simp only [n1174,Prim.noAsk,n379_pure,n1173_pure] <;> rfl
def n1175 : Prim := .comp n1 n1174
theorem n1175_pure : n1175.noAsk=true := by simp only [n1175,Prim.noAsk,n1_pure,n1174_pure] <;> rfl
def n1176 : Prim := .pair n1092 n1175
theorem n1176_pure : n1176.noAsk=true := by simp only [n1176,Prim.noAsk,n1092_pure,n1175_pure] <;> rfl
def n1177 : Prim := .pair n110 n1176
theorem n1177_pure : n1177.noAsk=true := by simp only [n1177,Prim.noAsk,n110_pure,n1176_pure] <;> rfl
def n1178 : Prim := .comp n1 n1177
theorem n1178_pure : n1178.noAsk=true := by simp only [n1178,Prim.noAsk,n1_pure,n1177_pure] <;> rfl
def n1179 : Prim := .pair n1074 n1178
theorem n1179_pure : n1179.noAsk=true := by simp only [n1179,Prim.noAsk,n1074_pure,n1178_pure] <;> rfl
def n1180 : Prim := .pair n379 n1179
theorem n1180_pure : n1180.noAsk=true := by simp only [n1180,Prim.noAsk,n379_pure,n1179_pure] <;> rfl
def n1181 : Prim := .comp n1 n1180
theorem n1181_pure : n1181.noAsk=true := by simp only [n1181,Prim.noAsk,n1_pure,n1180_pure] <;> rfl
def n1182 : Prim := .pair n1056 n1181
theorem n1182_pure : n1182.noAsk=true := by simp only [n1182,Prim.noAsk,n1056_pure,n1181_pure] <;> rfl
def n1183 : Prim := .pair n379 n1182
theorem n1183_pure : n1183.noAsk=true := by simp only [n1183,Prim.noAsk,n379_pure,n1182_pure] <;> rfl
def n1184 : Prim := .comp n1 n1183
theorem n1184_pure : n1184.noAsk=true := by simp only [n1184,Prim.noAsk,n1_pure,n1183_pure] <;> rfl
def n1185 : Prim := .pair n110 n1075
theorem n1185_pure : n1185.noAsk=true := by simp only [n1185,Prim.noAsk,n110_pure,n1075_pure] <;> rfl
def n1186 : Prim := .comp n1 n1185
theorem n1186_pure : n1186.noAsk=true := by simp only [n1186,Prim.noAsk,n1_pure,n1185_pure] <;> rfl
def n1187 : Prim := .pair n1059 n1186
theorem n1187_pure : n1187.noAsk=true := by simp only [n1187,Prim.noAsk,n1059_pure,n1186_pure] <;> rfl
def n1188 : Prim := .pair n110 n1187
theorem n1188_pure : n1188.noAsk=true := by simp only [n1188,Prim.noAsk,n110_pure,n1187_pure] <;> rfl
def n1189 : Prim := .comp n1 n1188
theorem n1189_pure : n1189.noAsk=true := by simp only [n1189,Prim.noAsk,n1_pure,n1188_pure] <;> rfl
def n1190 : Prim := .pair n379 n1048
theorem n1190_pure : n1190.noAsk=true := by simp only [n1190,Prim.noAsk,n379_pure,n1048_pure] <;> rfl
def n1191 : Prim := .comp n1 n1190
theorem n1191_pure : n1191.noAsk=true := by simp only [n1191,Prim.noAsk,n1_pure,n1190_pure] <;> rfl
def n1192 : Prim := .pair n1038 n1191
theorem n1192_pure : n1192.noAsk=true := by simp only [n1192,Prim.noAsk,n1038_pure,n1191_pure] <;> rfl
def n1193 : Prim := .pair n114 n1192
theorem n1193_pure : n1193.noAsk=true := by simp only [n1193,Prim.noAsk,n114_pure,n1192_pure] <;> rfl
def n1194 : Prim := .comp n1 n1193
theorem n1194_pure : n1194.noAsk=true := by simp only [n1194,Prim.noAsk,n1_pure,n1193_pure] <;> rfl
def n1195 : Prim := .pair n1194 n1053
theorem n1195_pure : n1195.noAsk=true := by simp only [n1195,Prim.noAsk,n1194_pure,n1053_pure] <;> rfl
def n1196 : Prim := .pair n379 n1195
theorem n1196_pure : n1196.noAsk=true := by simp only [n1196,Prim.noAsk,n379_pure,n1195_pure] <;> rfl
def n1197 : Prim := .comp n1 n1196
theorem n1197_pure : n1197.noAsk=true := by simp only [n1197,Prim.noAsk,n1_pure,n1196_pure] <;> rfl
def n1198 : Prim := .pair n1047 n1197
theorem n1198_pure : n1198.noAsk=true := by simp only [n1198,Prim.noAsk,n1047_pure,n1197_pure] <;> rfl
def n1199 : Prim := .pair n379 n1198
theorem n1199_pure : n1199.noAsk=true := by simp only [n1199,Prim.noAsk,n379_pure,n1198_pure] <;> rfl
def n1200 : Prim := .comp n1 n1199
theorem n1200_pure : n1200.noAsk=true := by simp only [n1200,Prim.noAsk,n1_pure,n1199_pure] <;> rfl
def n1201 : Prim := .pair n1098 n1045
theorem n1201_pure : n1201.noAsk=true := by simp only [n1201,Prim.noAsk,n1098_pure,n1045_pure] <;> rfl
def n1202 : Prim := .pair n379 n1201
theorem n1202_pure : n1202.noAsk=true := by simp only [n1202,Prim.noAsk,n379_pure,n1201_pure] <;> rfl
def n1203 : Prim := .comp n1 n1202
theorem n1203_pure : n1203.noAsk=true := by simp only [n1203,Prim.noAsk,n1_pure,n1202_pure] <;> rfl
def n1204 : Prim := .pair n1200 n1203
theorem n1204_pure : n1204.noAsk=true := by simp only [n1204,Prim.noAsk,n1200_pure,n1203_pure] <;> rfl
def n1205 : Prim := .pair n379 n1204
theorem n1205_pure : n1205.noAsk=true := by simp only [n1205,Prim.noAsk,n379_pure,n1204_pure] <;> rfl
def n1206 : Prim := .comp n1 n1205
theorem n1206_pure : n1206.noAsk=true := by simp only [n1206,Prim.noAsk,n1_pure,n1205_pure] <;> rfl
def n1207 : Prim := .pair n1038 n1154
theorem n1207_pure : n1207.noAsk=true := by simp only [n1207,Prim.noAsk,n1038_pure,n1154_pure] <;> rfl
def n1208 : Prim := .pair n114 n1207
theorem n1208_pure : n1208.noAsk=true := by simp only [n1208,Prim.noAsk,n114_pure,n1207_pure] <;> rfl
def n1209 : Prim := .comp n1 n1208
theorem n1209_pure : n1209.noAsk=true := by simp only [n1209,Prim.noAsk,n1_pure,n1208_pure] <;> rfl
def n1210 : Prim := .pair n1145 n1050
theorem n1210_pure : n1210.noAsk=true := by simp only [n1210,Prim.noAsk,n1145_pure,n1050_pure] <;> rfl
def n1211 : Prim := .pair n379 n1210
theorem n1211_pure : n1211.noAsk=true := by simp only [n1211,Prim.noAsk,n379_pure,n1210_pure] <;> rfl
def n1212 : Prim := .comp n1 n1211
theorem n1212_pure : n1212.noAsk=true := by simp only [n1212,Prim.noAsk,n1_pure,n1211_pure] <;> rfl
def n1213 : Prim := .pair n1080 n1212
theorem n1213_pure : n1213.noAsk=true := by simp only [n1213,Prim.noAsk,n1080_pure,n1212_pure] <;> rfl
def n1214 : Prim := .pair n379 n1213
theorem n1214_pure : n1214.noAsk=true := by simp only [n1214,Prim.noAsk,n379_pure,n1213_pure] <;> rfl
def n1215 : Prim := .comp n1 n1214
theorem n1215_pure : n1215.noAsk=true := by simp only [n1215,Prim.noAsk,n1_pure,n1214_pure] <;> rfl
def n1216 : Prim := .pair n1050 n1215
theorem n1216_pure : n1216.noAsk=true := by simp only [n1216,Prim.noAsk,n1050_pure,n1215_pure] <;> rfl
def n1217 : Prim := .pair n110 n1216
theorem n1217_pure : n1217.noAsk=true := by simp only [n1217,Prim.noAsk,n110_pure,n1216_pure] <;> rfl
def n1218 : Prim := .comp n1 n1217
theorem n1218_pure : n1218.noAsk=true := by simp only [n1218,Prim.noAsk,n1_pure,n1217_pure] <;> rfl
def n1219 : Prim := .pair n1209 n1218
theorem n1219_pure : n1219.noAsk=true := by simp only [n1219,Prim.noAsk,n1209_pure,n1218_pure] <;> rfl
def n1220 : Prim := .pair n379 n1219
theorem n1220_pure : n1220.noAsk=true := by simp only [n1220,Prim.noAsk,n379_pure,n1219_pure] <;> rfl
def n1221 : Prim := .comp n1 n1220
theorem n1221_pure : n1221.noAsk=true := by simp only [n1221,Prim.noAsk,n1_pure,n1220_pure] <;> rfl
def n1222 : Prim := .pair n1050 n1050
theorem n1222_pure : n1222.noAsk=true := by simp only [n1222,Prim.noAsk,n1050_pure,n1050_pure] <;> rfl
def n1223 : Prim := .pair n110 n1222
theorem n1223_pure : n1223.noAsk=true := by simp only [n1223,Prim.noAsk,n110_pure,n1222_pure] <;> rfl
def n1224 : Prim := .comp n1 n1223
theorem n1224_pure : n1224.noAsk=true := by simp only [n1224,Prim.noAsk,n1_pure,n1223_pure] <;> rfl
def n1225 : Prim := .pair n1065 n1224
theorem n1225_pure : n1225.noAsk=true := by simp only [n1225,Prim.noAsk,n1065_pure,n1224_pure] <;> rfl
def n1226 : Prim := .pair n379 n1225
theorem n1226_pure : n1226.noAsk=true := by simp only [n1226,Prim.noAsk,n379_pure,n1225_pure] <;> rfl
def n1227 : Prim := .comp n1 n1226
theorem n1227_pure : n1227.noAsk=true := by simp only [n1227,Prim.noAsk,n1_pure,n1226_pure] <;> rfl
def n1228 : Prim := .pair n1227 n1059
theorem n1228_pure : n1228.noAsk=true := by simp only [n1228,Prim.noAsk,n1227_pure,n1059_pure] <;> rfl
def n1229 : Prim := .pair n379 n1228
theorem n1229_pure : n1229.noAsk=true := by simp only [n1229,Prim.noAsk,n379_pure,n1228_pure] <;> rfl
def n1230 : Prim := .comp n1 n1229
theorem n1230_pure : n1230.noAsk=true := by simp only [n1230,Prim.noAsk,n1_pure,n1229_pure] <;> rfl
def n1231 : Prim := .pair n1041 n1230
theorem n1231_pure : n1231.noAsk=true := by simp only [n1231,Prim.noAsk,n1041_pure,n1230_pure] <;> rfl
def n1232 : Prim := .pair n114 n1231
theorem n1232_pure : n1232.noAsk=true := by simp only [n1232,Prim.noAsk,n114_pure,n1231_pure] <;> rfl
def n1233 : Prim := .comp n1 n1232
theorem n1233_pure : n1233.noAsk=true := by simp only [n1233,Prim.noAsk,n1_pure,n1232_pure] <;> rfl
def n1234 : Prim := .pair n1233 n1053
theorem n1234_pure : n1234.noAsk=true := by simp only [n1234,Prim.noAsk,n1233_pure,n1053_pure] <;> rfl
def n1235 : Prim := .pair n379 n1234
theorem n1235_pure : n1235.noAsk=true := by simp only [n1235,Prim.noAsk,n379_pure,n1234_pure] <;> rfl
def n1236 : Prim := .comp n1 n1235
theorem n1236_pure : n1236.noAsk=true := by simp only [n1236,Prim.noAsk,n1_pure,n1235_pure] <;> rfl
def n1237 : Prim := .pair n1236 n1047
theorem n1237_pure : n1237.noAsk=true := by simp only [n1237,Prim.noAsk,n1236_pure,n1047_pure] <;> rfl
def n1238 : Prim := .pair n379 n1237
theorem n1238_pure : n1238.noAsk=true := by simp only [n1238,Prim.noAsk,n379_pure,n1237_pure] <;> rfl
def n1239 : Prim := .comp n1 n1238
theorem n1239_pure : n1239.noAsk=true := by simp only [n1239,Prim.noAsk,n1_pure,n1238_pure] <;> rfl
def n1240 : Prim := .pair n1045 n1239
theorem n1240_pure : n1240.noAsk=true := by simp only [n1240,Prim.noAsk,n1045_pure,n1239_pure] <;> rfl
def n1241 : Prim := .pair n110 n1240
theorem n1241_pure : n1241.noAsk=true := by simp only [n1241,Prim.noAsk,n110_pure,n1240_pure] <;> rfl
def n1242 : Prim := .comp n1 n1241
theorem n1242_pure : n1242.noAsk=true := by simp only [n1242,Prim.noAsk,n1_pure,n1241_pure] <;> rfl
def n1243 : Prim := .pair n1065 n1242
theorem n1243_pure : n1243.noAsk=true := by simp only [n1243,Prim.noAsk,n1065_pure,n1242_pure] <;> rfl
def n1244 : Prim := .pair n379 n1243
theorem n1244_pure : n1244.noAsk=true := by simp only [n1244,Prim.noAsk,n379_pure,n1243_pure] <;> rfl
def n1245 : Prim := .comp n1 n1244
theorem n1245_pure : n1245.noAsk=true := by simp only [n1245,Prim.noAsk,n1_pure,n1244_pure] <;> rfl
def n1246 : Prim := .pair n1245 n1045
theorem n1246_pure : n1246.noAsk=true := by simp only [n1246,Prim.noAsk,n1245_pure,n1045_pure] <;> rfl
def n1247 : Prim := .pair n379 n1246
theorem n1247_pure : n1247.noAsk=true := by simp only [n1247,Prim.noAsk,n379_pure,n1246_pure] <;> rfl
def n1248 : Prim := .comp n1 n1247
theorem n1248_pure : n1248.noAsk=true := by simp only [n1248,Prim.noAsk,n1_pure,n1247_pure] <;> rfl
def n1249 : Prim := .pair n1038 n1248
theorem n1249_pure : n1249.noAsk=true := by simp only [n1249,Prim.noAsk,n1038_pure,n1248_pure] <;> rfl
def n1250 : Prim := .pair n114 n1249
theorem n1250_pure : n1250.noAsk=true := by simp only [n1250,Prim.noAsk,n114_pure,n1249_pure] <;> rfl
def n1251 : Prim := .comp n1 n1250
theorem n1251_pure : n1251.noAsk=true := by simp only [n1251,Prim.noAsk,n1_pure,n1250_pure] <;> rfl
def n1252 : Prim := .pair n1056 n1212
theorem n1252_pure : n1252.noAsk=true := by simp only [n1252,Prim.noAsk,n1056_pure,n1212_pure] <;> rfl
def n1253 : Prim := .pair n379 n1252
theorem n1253_pure : n1253.noAsk=true := by simp only [n1253,Prim.noAsk,n379_pure,n1252_pure] <;> rfl
def n1254 : Prim := .comp n1 n1253
theorem n1254_pure : n1254.noAsk=true := by simp only [n1254,Prim.noAsk,n1_pure,n1253_pure] <;> rfl
def n1255 : Prim := .pair n1080 n1254
theorem n1255_pure : n1255.noAsk=true := by simp only [n1255,Prim.noAsk,n1080_pure,n1254_pure] <;> rfl
def n1256 : Prim := .pair n379 n1255
theorem n1256_pure : n1256.noAsk=true := by simp only [n1256,Prim.noAsk,n379_pure,n1255_pure] <;> rfl
def n1257 : Prim := .comp n1 n1256
theorem n1257_pure : n1257.noAsk=true := by simp only [n1257,Prim.noAsk,n1_pure,n1256_pure] <;> rfl
def n1258 : Prim := .pair n1050 n1257
theorem n1258_pure : n1258.noAsk=true := by simp only [n1258,Prim.noAsk,n1050_pure,n1257_pure] <;> rfl
def n1259 : Prim := .pair n110 n1258
theorem n1259_pure : n1259.noAsk=true := by simp only [n1259,Prim.noAsk,n110_pure,n1258_pure] <;> rfl
def n1260 : Prim := .comp n1 n1259
theorem n1260_pure : n1260.noAsk=true := by simp only [n1260,Prim.noAsk,n1_pure,n1259_pure] <;> rfl
def n1261 : Prim := .pair n1251 n1260
theorem n1261_pure : n1261.noAsk=true := by simp only [n1261,Prim.noAsk,n1251_pure,n1260_pure] <;> rfl
def n1262 : Prim := .pair n379 n1261
theorem n1262_pure : n1262.noAsk=true := by simp only [n1262,Prim.noAsk,n379_pure,n1261_pure] <;> rfl
def n1263 : Prim := .comp n1 n1262
theorem n1263_pure : n1263.noAsk=true := by simp only [n1263,Prim.noAsk,n1_pure,n1262_pure] <;> rfl
def n1264 : Prim := .pair n1221 n1263
theorem n1264_pure : n1264.noAsk=true := by simp only [n1264,Prim.noAsk,n1221_pure,n1263_pure] <;> rfl
def n1265 : Prim := .pair n110 n1264
theorem n1265_pure : n1265.noAsk=true := by simp only [n1265,Prim.noAsk,n110_pure,n1264_pure] <;> rfl
def n1266 : Prim := .comp n1 n1265
theorem n1266_pure : n1266.noAsk=true := by simp only [n1266,Prim.noAsk,n1_pure,n1265_pure] <;> rfl
def n1267 : Prim := .pair n1065 n1266
theorem n1267_pure : n1267.noAsk=true := by simp only [n1267,Prim.noAsk,n1065_pure,n1266_pure] <;> rfl
def n1268 : Prim := .pair n379 n1267
theorem n1268_pure : n1268.noAsk=true := by simp only [n1268,Prim.noAsk,n379_pure,n1267_pure] <;> rfl
def n1269 : Prim := .comp n1 n1268
theorem n1269_pure : n1269.noAsk=true := by simp only [n1269,Prim.noAsk,n1_pure,n1268_pure] <;> rfl
def n1270 : Prim := .pair n1151 n1045
theorem n1270_pure : n1270.noAsk=true := by simp only [n1270,Prim.noAsk,n1151_pure,n1045_pure] <;> rfl
def n1271 : Prim := .pair n379 n1270
theorem n1271_pure : n1271.noAsk=true := by simp only [n1271,Prim.noAsk,n379_pure,n1270_pure] <;> rfl
def n1272 : Prim := .comp n1 n1271
theorem n1272_pure : n1272.noAsk=true := by simp only [n1272,Prim.noAsk,n1_pure,n1271_pure] <;> rfl
def n1273 : Prim := .pair n1045 n1197
theorem n1273_pure : n1273.noAsk=true := by simp only [n1273,Prim.noAsk,n1045_pure,n1197_pure] <;> rfl
def n1274 : Prim := .pair n379 n1273
theorem n1274_pure : n1274.noAsk=true := by simp only [n1274,Prim.noAsk,n379_pure,n1273_pure] <;> rfl
def n1275 : Prim := .comp n1 n1274
theorem n1275_pure : n1275.noAsk=true := by simp only [n1275,Prim.noAsk,n1_pure,n1274_pure] <;> rfl
def n1276 : Prim := .pair n1275 n1098
theorem n1276_pure : n1276.noAsk=true := by simp only [n1276,Prim.noAsk,n1275_pure,n1098_pure] <;> rfl
def n1277 : Prim := .pair n379 n1276
theorem n1277_pure : n1277.noAsk=true := by simp only [n1277,Prim.noAsk,n379_pure,n1276_pure] <;> rfl
def n1278 : Prim := .comp n1 n1277
theorem n1278_pure : n1278.noAsk=true := by simp only [n1278,Prim.noAsk,n1_pure,n1277_pure] <;> rfl
def n1279 : Prim := .pair n1047 n1278
theorem n1279_pure : n1279.noAsk=true := by simp only [n1279,Prim.noAsk,n1047_pure,n1278_pure] <;> rfl
def n1280 : Prim := .pair n379 n1279
theorem n1280_pure : n1280.noAsk=true := by simp only [n1280,Prim.noAsk,n379_pure,n1279_pure] <;> rfl
def n1281 : Prim := .comp n1 n1280
theorem n1281_pure : n1281.noAsk=true := by simp only [n1281,Prim.noAsk,n1_pure,n1280_pure] <;> rfl
def n1282 : Prim := .pair n1045 n1281
theorem n1282_pure : n1282.noAsk=true := by simp only [n1282,Prim.noAsk,n1045_pure,n1281_pure] <;> rfl
def n1283 : Prim := .pair n379 n1282
theorem n1283_pure : n1283.noAsk=true := by simp only [n1283,Prim.noAsk,n379_pure,n1282_pure] <;> rfl
def n1284 : Prim := .comp n1 n1283
theorem n1284_pure : n1284.noAsk=true := by simp only [n1284,Prim.noAsk,n1_pure,n1283_pure] <;> rfl
def n1285 : Prim := .pair n1284 n1045
theorem n1285_pure : n1285.noAsk=true := by simp only [n1285,Prim.noAsk,n1284_pure,n1045_pure] <;> rfl
def n1286 : Prim := .pair n379 n1285
theorem n1286_pure : n1286.noAsk=true := by simp only [n1286,Prim.noAsk,n379_pure,n1285_pure] <;> rfl
def n1287 : Prim := .comp n1 n1286
theorem n1287_pure : n1287.noAsk=true := by simp only [n1287,Prim.noAsk,n1_pure,n1286_pure] <;> rfl
def n1288 : Prim := .pair n1272 n1287
theorem n1288_pure : n1288.noAsk=true := by simp only [n1288,Prim.noAsk,n1272_pure,n1287_pure] <;> rfl
def n1289 : Prim := .pair n110 n1288
theorem n1289_pure : n1289.noAsk=true := by simp only [n1289,Prim.noAsk,n110_pure,n1288_pure] <;> rfl
def n1290 : Prim := .comp n1 n1289
theorem n1290_pure : n1290.noAsk=true := by simp only [n1290,Prim.noAsk,n1_pure,n1289_pure] <;> rfl
def n1291 : Prim := .pair n1269 n1290
theorem n1291_pure : n1291.noAsk=true := by simp only [n1291,Prim.noAsk,n1269_pure,n1290_pure] <;> rfl
def n1292 : Prim := .pair n379 n1291
theorem n1292_pure : n1292.noAsk=true := by simp only [n1292,Prim.noAsk,n379_pure,n1291_pure] <;> rfl
def n1293 : Prim := .comp n1 n1292
theorem n1293_pure : n1293.noAsk=true := by simp only [n1293,Prim.noAsk,n1_pure,n1292_pure] <;> rfl
def n1294 : Prim := .pair n1293 n1045
theorem n1294_pure : n1294.noAsk=true := by simp only [n1294,Prim.noAsk,n1293_pure,n1045_pure] <;> rfl
def n1295 : Prim := .pair n379 n1294
theorem n1295_pure : n1295.noAsk=true := by simp only [n1295,Prim.noAsk,n379_pure,n1294_pure] <;> rfl
def n1296 : Prim := .comp n1 n1295
theorem n1296_pure : n1296.noAsk=true := by simp only [n1296,Prim.noAsk,n1_pure,n1295_pure] <;> rfl
def n1297 : Prim := .pair n1038 n1296
theorem n1297_pure : n1297.noAsk=true := by simp only [n1297,Prim.noAsk,n1038_pure,n1296_pure] <;> rfl
def n1298 : Prim := .pair n114 n1297
theorem n1298_pure : n1298.noAsk=true := by simp only [n1298,Prim.noAsk,n114_pure,n1297_pure] <;> rfl
def n1299 : Prim := .comp n1 n1298
theorem n1299_pure : n1299.noAsk=true := by simp only [n1299,Prim.noAsk,n1_pure,n1298_pure] <;> rfl
def n1300 : Prim := .pair n1080 n1047
theorem n1300_pure : n1300.noAsk=true := by simp only [n1300,Prim.noAsk,n1080_pure,n1047_pure] <;> rfl
def n1301 : Prim := .pair n379 n1300
theorem n1301_pure : n1301.noAsk=true := by simp only [n1301,Prim.noAsk,n379_pure,n1300_pure] <;> rfl
def n1302 : Prim := .comp n1 n1301
theorem n1302_pure : n1302.noAsk=true := by simp only [n1302,Prim.noAsk,n1_pure,n1301_pure] <;> rfl
def n1303 : Prim := .pair n1080 n1302
theorem n1303_pure : n1303.noAsk=true := by simp only [n1303,Prim.noAsk,n1080_pure,n1302_pure] <;> rfl
def n1304 : Prim := .pair n379 n1303
theorem n1304_pure : n1304.noAsk=true := by simp only [n1304,Prim.noAsk,n379_pure,n1303_pure] <;> rfl
def n1305 : Prim := .comp n1 n1304
theorem n1305_pure : n1305.noAsk=true := by simp only [n1305,Prim.noAsk,n1_pure,n1304_pure] <;> rfl
def n1306 : Prim := .pair n1050 n1305
theorem n1306_pure : n1306.noAsk=true := by simp only [n1306,Prim.noAsk,n1050_pure,n1305_pure] <;> rfl
def n1307 : Prim := .pair n110 n1306
theorem n1307_pure : n1307.noAsk=true := by simp only [n1307,Prim.noAsk,n110_pure,n1306_pure] <;> rfl
def n1308 : Prim := .comp n1 n1307
theorem n1308_pure : n1308.noAsk=true := by simp only [n1308,Prim.noAsk,n1_pure,n1307_pure] <;> rfl
def n1309 : Prim := .pair n1299 n1308
theorem n1309_pure : n1309.noAsk=true := by simp only [n1309,Prim.noAsk,n1299_pure,n1308_pure] <;> rfl
def n1310 : Prim := .pair n379 n1309
theorem n1310_pure : n1310.noAsk=true := by simp only [n1310,Prim.noAsk,n379_pure,n1309_pure] <;> rfl
def n1311 : Prim := .comp n1 n1310
theorem n1311_pure : n1311.noAsk=true := by simp only [n1311,Prim.noAsk,n1_pure,n1310_pure] <;> rfl
def n1312 : Prim := .pair n1272 n1045
theorem n1312_pure : n1312.noAsk=true := by simp only [n1312,Prim.noAsk,n1272_pure,n1045_pure] <;> rfl
def n1313 : Prim := .pair n379 n1312
theorem n1313_pure : n1313.noAsk=true := by simp only [n1313,Prim.noAsk,n379_pure,n1312_pure] <;> rfl
def n1314 : Prim := .comp n1 n1313
theorem n1314_pure : n1314.noAsk=true := by simp only [n1314,Prim.noAsk,n1_pure,n1313_pure] <;> rfl
def n1315 : Prim := .pair n1038 n1314
theorem n1315_pure : n1315.noAsk=true := by simp only [n1315,Prim.noAsk,n1038_pure,n1314_pure] <;> rfl
def n1316 : Prim := .pair n114 n1315
theorem n1316_pure : n1316.noAsk=true := by simp only [n1316,Prim.noAsk,n114_pure,n1315_pure] <;> rfl
def n1317 : Prim := .comp n1 n1316
theorem n1317_pure : n1317.noAsk=true := by simp only [n1317,Prim.noAsk,n1_pure,n1316_pure] <;> rfl
def n1318 : Prim := .pair n1056 n1302
theorem n1318_pure : n1318.noAsk=true := by simp only [n1318,Prim.noAsk,n1056_pure,n1302_pure] <;> rfl
def n1319 : Prim := .pair n379 n1318
theorem n1319_pure : n1319.noAsk=true := by simp only [n1319,Prim.noAsk,n379_pure,n1318_pure] <;> rfl
def n1320 : Prim := .comp n1 n1319
theorem n1320_pure : n1320.noAsk=true := by simp only [n1320,Prim.noAsk,n1_pure,n1319_pure] <;> rfl
def n1321 : Prim := .pair n1080 n1320
theorem n1321_pure : n1321.noAsk=true := by simp only [n1321,Prim.noAsk,n1080_pure,n1320_pure] <;> rfl
def n1322 : Prim := .pair n379 n1321
theorem n1322_pure : n1322.noAsk=true := by simp only [n1322,Prim.noAsk,n379_pure,n1321_pure] <;> rfl
def n1323 : Prim := .comp n1 n1322
theorem n1323_pure : n1323.noAsk=true := by simp only [n1323,Prim.noAsk,n1_pure,n1322_pure] <;> rfl
def n1324 : Prim := .pair n1050 n1323
theorem n1324_pure : n1324.noAsk=true := by simp only [n1324,Prim.noAsk,n1050_pure,n1323_pure] <;> rfl
def n1325 : Prim := .pair n110 n1324
theorem n1325_pure : n1325.noAsk=true := by simp only [n1325,Prim.noAsk,n110_pure,n1324_pure] <;> rfl
def n1326 : Prim := .comp n1 n1325
theorem n1326_pure : n1326.noAsk=true := by simp only [n1326,Prim.noAsk,n1_pure,n1325_pure] <;> rfl
def n1327 : Prim := .pair n1317 n1326
theorem n1327_pure : n1327.noAsk=true := by simp only [n1327,Prim.noAsk,n1317_pure,n1326_pure] <;> rfl
def n1328 : Prim := .pair n379 n1327
theorem n1328_pure : n1328.noAsk=true := by simp only [n1328,Prim.noAsk,n379_pure,n1327_pure] <;> rfl
def n1329 : Prim := .comp n1 n1328
theorem n1329_pure : n1329.noAsk=true := by simp only [n1329,Prim.noAsk,n1_pure,n1328_pure] <;> rfl
def n1330 : Prim := .pair n1311 n1329
theorem n1330_pure : n1330.noAsk=true := by simp only [n1330,Prim.noAsk,n1311_pure,n1329_pure] <;> rfl
def n1331 : Prim := .pair n110 n1330
theorem n1331_pure : n1331.noAsk=true := by simp only [n1331,Prim.noAsk,n110_pure,n1330_pure] <;> rfl
def n1332 : Prim := .comp n1 n1331
theorem n1332_pure : n1332.noAsk=true := by simp only [n1332,Prim.noAsk,n1_pure,n1331_pure] <;> rfl
def n1333 : Prim := .pair n1065 n1332
theorem n1333_pure : n1333.noAsk=true := by simp only [n1333,Prim.noAsk,n1065_pure,n1332_pure] <;> rfl
def n1334 : Prim := .pair n379 n1333
theorem n1334_pure : n1334.noAsk=true := by simp only [n1334,Prim.noAsk,n379_pure,n1333_pure] <;> rfl
def n1335 : Prim := .comp n1 n1334
theorem n1335_pure : n1335.noAsk=true := by simp only [n1335,Prim.noAsk,n1_pure,n1334_pure] <;> rfl
def n1336 : Prim := .pair n1089 n1045
theorem n1336_pure : n1336.noAsk=true := by simp only [n1336,Prim.noAsk,n1089_pure,n1045_pure] <;> rfl
def n1337 : Prim := .pair n379 n1336
theorem n1337_pure : n1337.noAsk=true := by simp only [n1337,Prim.noAsk,n379_pure,n1336_pure] <;> rfl
def n1338 : Prim := .comp n1 n1337
theorem n1338_pure : n1338.noAsk=true := by simp only [n1338,Prim.noAsk,n1_pure,n1337_pure] <;> rfl
def n1339 : Prim := .pair n1080 n1338
theorem n1339_pure : n1339.noAsk=true := by simp only [n1339,Prim.noAsk,n1080_pure,n1338_pure] <;> rfl
def n1340 : Prim := .pair n379 n1339
theorem n1340_pure : n1340.noAsk=true := by simp only [n1340,Prim.noAsk,n379_pure,n1339_pure] <;> rfl
def n1341 : Prim := .comp n1 n1340
theorem n1341_pure : n1341.noAsk=true := by simp only [n1341,Prim.noAsk,n1_pure,n1340_pure] <;> rfl
def n1342 : Prim := .pair n1341 n1302
theorem n1342_pure : n1342.noAsk=true := by simp only [n1342,Prim.noAsk,n1341_pure,n1302_pure] <;> rfl
def n1343 : Prim := .pair n110 n1342
theorem n1343_pure : n1343.noAsk=true := by simp only [n1343,Prim.noAsk,n110_pure,n1342_pure] <;> rfl
def n1344 : Prim := .comp n1 n1343
theorem n1344_pure : n1344.noAsk=true := by simp only [n1344,Prim.noAsk,n1_pure,n1343_pure] <;> rfl
def n1345 : Prim := .pair n1074 n1344
theorem n1345_pure : n1345.noAsk=true := by simp only [n1345,Prim.noAsk,n1074_pure,n1344_pure] <;> rfl
def n1346 : Prim := .pair n379 n1345
theorem n1346_pure : n1346.noAsk=true := by simp only [n1346,Prim.noAsk,n379_pure,n1345_pure] <;> rfl
def n1347 : Prim := .comp n1 n1346
theorem n1347_pure : n1347.noAsk=true := by simp only [n1347,Prim.noAsk,n1_pure,n1346_pure] <;> rfl
def n1348 : Prim := .pair n1335 n1347
theorem n1348_pure : n1348.noAsk=true := by simp only [n1348,Prim.noAsk,n1335_pure,n1347_pure] <;> rfl
def n1349 : Prim := .pair n110 n1348
theorem n1349_pure : n1349.noAsk=true := by simp only [n1349,Prim.noAsk,n110_pure,n1348_pure] <;> rfl
def n1350 : Prim := .comp n1 n1349
theorem n1350_pure : n1350.noAsk=true := by simp only [n1350,Prim.noAsk,n1_pure,n1349_pure] <;> rfl
def n1351 : Prim := .pair n1206 n1350
theorem n1351_pure : n1351.noAsk=true := by simp only [n1351,Prim.noAsk,n1206_pure,n1350_pure] <;> rfl
def n1352 : Prim := .pair n110 n1351
theorem n1352_pure : n1352.noAsk=true := by simp only [n1352,Prim.noAsk,n110_pure,n1351_pure] <;> rfl
def n1353 : Prim := .comp n1 n1352
theorem n1353_pure : n1353.noAsk=true := by simp only [n1353,Prim.noAsk,n1_pure,n1352_pure] <;> rfl
def n1354 : Prim := .pair n1034 n1148
theorem n1354_pure : n1354.noAsk=true := by simp only [n1354,Prim.noAsk,n1034_pure,n1148_pure] <;> rfl
def n1355 : Prim := .pair n379 n1354
theorem n1355_pure : n1355.noAsk=true := by simp only [n1355,Prim.noAsk,n379_pure,n1354_pure] <;> rfl
def n1356 : Prim := .comp n1 n1355
theorem n1356_pure : n1356.noAsk=true := by simp only [n1356,Prim.noAsk,n1_pure,n1355_pure] <;> rfl
def n1357 : Prim := .pair n1356 n1045
theorem n1357_pure : n1357.noAsk=true := by simp only [n1357,Prim.noAsk,n1356_pure,n1045_pure] <;> rfl
def n1358 : Prim := .pair n379 n1357
theorem n1358_pure : n1358.noAsk=true := by simp only [n1358,Prim.noAsk,n379_pure,n1357_pure] <;> rfl
def n1359 : Prim := .comp n1 n1358
theorem n1359_pure : n1359.noAsk=true := by simp only [n1359,Prim.noAsk,n1_pure,n1358_pure] <;> rfl
def n1360 : Prim := .pair n1038 n1359
theorem n1360_pure : n1360.noAsk=true := by simp only [n1360,Prim.noAsk,n1038_pure,n1359_pure] <;> rfl
def n1361 : Prim := .pair n114 n1360
theorem n1361_pure : n1361.noAsk=true := by simp only [n1361,Prim.noAsk,n114_pure,n1360_pure] <;> rfl
def n1362 : Prim := .comp n1 n1361
theorem n1362_pure : n1362.noAsk=true := by simp only [n1362,Prim.noAsk,n1_pure,n1361_pure] <;> rfl
def n1363 : Prim := .pair n1197 n1059
theorem n1363_pure : n1363.noAsk=true := by simp only [n1363,Prim.noAsk,n1197_pure,n1059_pure] <;> rfl
def n1364 : Prim := .pair n379 n1363
theorem n1364_pure : n1364.noAsk=true := by simp only [n1364,Prim.noAsk,n379_pure,n1363_pure] <;> rfl
def n1365 : Prim := .comp n1 n1364
theorem n1365_pure : n1365.noAsk=true := by simp only [n1365,Prim.noAsk,n1_pure,n1364_pure] <;> rfl
def n1366 : Prim := .pair n1050 n1365
theorem n1366_pure : n1366.noAsk=true := by simp only [n1366,Prim.noAsk,n1050_pure,n1365_pure] <;> rfl
def n1367 : Prim := .pair n114 n1366
theorem n1367_pure : n1367.noAsk=true := by simp only [n1367,Prim.noAsk,n114_pure,n1366_pure] <;> rfl
def n1368 : Prim := .comp n1 n1367
theorem n1368_pure : n1368.noAsk=true := by simp only [n1368,Prim.noAsk,n1_pure,n1367_pure] <;> rfl
def n1369 : Prim := .pair n110 n1042
theorem n1369_pure : n1369.noAsk=true := by simp only [n1369,Prim.noAsk,n110_pure,n1042_pure] <;> rfl
def n1370 : Prim := .comp n1 n1369
theorem n1370_pure : n1370.noAsk=true := by simp only [n1370,Prim.noAsk,n1_pure,n1369_pure] <;> rfl
def n1371 : Prim := .pair n1095 n1370
theorem n1371_pure : n1371.noAsk=true := by simp only [n1371,Prim.noAsk,n1095_pure,n1370_pure] <;> rfl
def n1372 : Prim := .pair n110 n1371
theorem n1372_pure : n1372.noAsk=true := by simp only [n1372,Prim.noAsk,n110_pure,n1371_pure] <;> rfl
def n1373 : Prim := .comp n1 n1372
theorem n1373_pure : n1373.noAsk=true := by simp only [n1373,Prim.noAsk,n1_pure,n1372_pure] <;> rfl
def n1374 : Prim := .pair n1368 n1373
theorem n1374_pure : n1374.noAsk=true := by simp only [n1374,Prim.noAsk,n1368_pure,n1373_pure] <;> rfl
def n1375 : Prim := .pair n379 n1374
theorem n1375_pure : n1375.noAsk=true := by simp only [n1375,Prim.noAsk,n379_pure,n1374_pure] <;> rfl
def n1376 : Prim := .comp n1 n1375
theorem n1376_pure : n1376.noAsk=true := by simp only [n1376,Prim.noAsk,n1_pure,n1375_pure] <;> rfl
def n1377 : Prim := .pair n1370 n1095
theorem n1377_pure : n1377.noAsk=true := by simp only [n1377,Prim.noAsk,n1370_pure,n1095_pure] <;> rfl
def n1378 : Prim := .pair n110 n1377
theorem n1378_pure : n1378.noAsk=true := by simp only [n1378,Prim.noAsk,n110_pure,n1377_pure] <;> rfl
def n1379 : Prim := .comp n1 n1378
theorem n1379_pure : n1379.noAsk=true := by simp only [n1379,Prim.noAsk,n1_pure,n1378_pure] <;> rfl
def n1380 : Prim := .pair n1368 n1379
theorem n1380_pure : n1380.noAsk=true := by simp only [n1380,Prim.noAsk,n1368_pure,n1379_pure] <;> rfl
def n1381 : Prim := .pair n379 n1380
theorem n1381_pure : n1381.noAsk=true := by simp only [n1381,Prim.noAsk,n379_pure,n1380_pure] <;> rfl
def n1382 : Prim := .comp n1 n1381
theorem n1382_pure : n1382.noAsk=true := by simp only [n1382,Prim.noAsk,n1_pure,n1381_pure] <;> rfl
def n1383 : Prim := .pair n1376 n1382
theorem n1383_pure : n1383.noAsk=true := by simp only [n1383,Prim.noAsk,n1376_pure,n1382_pure] <;> rfl
def n1384 : Prim := .pair n110 n1383
theorem n1384_pure : n1384.noAsk=true := by simp only [n1384,Prim.noAsk,n110_pure,n1383_pure] <;> rfl
def n1385 : Prim := .comp n1 n1384
theorem n1385_pure : n1385.noAsk=true := by simp only [n1385,Prim.noAsk,n1_pure,n1384_pure] <;> rfl
def n1386 : Prim := .pair n1065 n1385
theorem n1386_pure : n1386.noAsk=true := by simp only [n1386,Prim.noAsk,n1065_pure,n1385_pure] <;> rfl
def n1387 : Prim := .pair n379 n1386
theorem n1387_pure : n1387.noAsk=true := by simp only [n1387,Prim.noAsk,n379_pure,n1386_pure] <;> rfl
def n1388 : Prim := .comp n1 n1387
theorem n1388_pure : n1388.noAsk=true := by simp only [n1388,Prim.noAsk,n1_pure,n1387_pure] <;> rfl
def n1389 : Prim := .pair n1056 n1388
theorem n1389_pure : n1389.noAsk=true := by simp only [n1389,Prim.noAsk,n1056_pure,n1388_pure] <;> rfl
def n1390 : Prim := .pair n379 n1389
theorem n1390_pure : n1390.noAsk=true := by simp only [n1390,Prim.noAsk,n379_pure,n1389_pure] <;> rfl
def n1391 : Prim := .comp n1 n1390
theorem n1391_pure : n1391.noAsk=true := by simp only [n1391,Prim.noAsk,n1_pure,n1390_pure] <;> rfl
def n1392 : Prim := .pair n1080 n1391
theorem n1392_pure : n1392.noAsk=true := by simp only [n1392,Prim.noAsk,n1080_pure,n1391_pure] <;> rfl
def n1393 : Prim := .pair n379 n1392
theorem n1393_pure : n1393.noAsk=true := by simp only [n1393,Prim.noAsk,n379_pure,n1392_pure] <;> rfl
def n1394 : Prim := .comp n1 n1393
theorem n1394_pure : n1394.noAsk=true := by simp only [n1394,Prim.noAsk,n1_pure,n1393_pure] <;> rfl
def n1395 : Prim := .pair n1050 n1394
theorem n1395_pure : n1395.noAsk=true := by simp only [n1395,Prim.noAsk,n1050_pure,n1394_pure] <;> rfl
def n1396 : Prim := .pair n110 n1395
theorem n1396_pure : n1396.noAsk=true := by simp only [n1396,Prim.noAsk,n110_pure,n1395_pure] <;> rfl
def n1397 : Prim := .comp n1 n1396
theorem n1397_pure : n1397.noAsk=true := by simp only [n1397,Prim.noAsk,n1_pure,n1396_pure] <;> rfl
def n1398 : Prim := .pair n1362 n1397
theorem n1398_pure : n1398.noAsk=true := by simp only [n1398,Prim.noAsk,n1362_pure,n1397_pure] <;> rfl
def n1399 : Prim := .pair n379 n1398
theorem n1399_pure : n1399.noAsk=true := by simp only [n1399,Prim.noAsk,n379_pure,n1398_pure] <;> rfl
def n1400 : Prim := .comp n1 n1399
theorem n1400_pure : n1400.noAsk=true := by simp only [n1400,Prim.noAsk,n1_pure,n1399_pure] <;> rfl
def n1401 : Prim := .pair n1038 n1045
theorem n1401_pure : n1401.noAsk=true := by simp only [n1401,Prim.noAsk,n1038_pure,n1045_pure] <;> rfl
def n1402 : Prim := .pair n379 n1401
theorem n1402_pure : n1402.noAsk=true := by simp only [n1402,Prim.noAsk,n379_pure,n1401_pure] <;> rfl
def n1403 : Prim := .comp n1 n1402
theorem n1403_pure : n1403.noAsk=true := by simp only [n1403,Prim.noAsk,n1_pure,n1402_pure] <;> rfl
def n1404 : Prim := .pair n1038 n1403
theorem n1404_pure : n1404.noAsk=true := by simp only [n1404,Prim.noAsk,n1038_pure,n1403_pure] <;> rfl
def n1405 : Prim := .pair n114 n1404
theorem n1405_pure : n1405.noAsk=true := by simp only [n1405,Prim.noAsk,n114_pure,n1404_pure] <;> rfl
def n1406 : Prim := .comp n1 n1405
theorem n1406_pure : n1406.noAsk=true := by simp only [n1406,Prim.noAsk,n1_pure,n1405_pure] <;> rfl
def n1407 : Prim := .pair n1056 n1391
theorem n1407_pure : n1407.noAsk=true := by simp only [n1407,Prim.noAsk,n1056_pure,n1391_pure] <;> rfl
def n1408 : Prim := .pair n379 n1407
theorem n1408_pure : n1408.noAsk=true := by simp only [n1408,Prim.noAsk,n379_pure,n1407_pure] <;> rfl
def n1409 : Prim := .comp n1 n1408
theorem n1409_pure : n1409.noAsk=true := by simp only [n1409,Prim.noAsk,n1_pure,n1408_pure] <;> rfl
def n1410 : Prim := .pair n1080 n1409
theorem n1410_pure : n1410.noAsk=true := by simp only [n1410,Prim.noAsk,n1080_pure,n1409_pure] <;> rfl
def n1411 : Prim := .pair n379 n1410
theorem n1411_pure : n1411.noAsk=true := by simp only [n1411,Prim.noAsk,n379_pure,n1410_pure] <;> rfl
def n1412 : Prim := .comp n1 n1411
theorem n1412_pure : n1412.noAsk=true := by simp only [n1412,Prim.noAsk,n1_pure,n1411_pure] <;> rfl
def n1413 : Prim := .pair n1050 n1412
theorem n1413_pure : n1413.noAsk=true := by simp only [n1413,Prim.noAsk,n1050_pure,n1412_pure] <;> rfl
def n1414 : Prim := .pair n110 n1413
theorem n1414_pure : n1414.noAsk=true := by simp only [n1414,Prim.noAsk,n110_pure,n1413_pure] <;> rfl
def n1415 : Prim := .comp n1 n1414
theorem n1415_pure : n1415.noAsk=true := by simp only [n1415,Prim.noAsk,n1_pure,n1414_pure] <;> rfl
def n1416 : Prim := .pair n1406 n1415
theorem n1416_pure : n1416.noAsk=true := by simp only [n1416,Prim.noAsk,n1406_pure,n1415_pure] <;> rfl
def n1417 : Prim := .pair n379 n1416
theorem n1417_pure : n1417.noAsk=true := by simp only [n1417,Prim.noAsk,n379_pure,n1416_pure] <;> rfl
def n1418 : Prim := .comp n1 n1417
theorem n1418_pure : n1418.noAsk=true := by simp only [n1418,Prim.noAsk,n1_pure,n1417_pure] <;> rfl
def n1419 : Prim := .pair n1400 n1418
theorem n1419_pure : n1419.noAsk=true := by simp only [n1419,Prim.noAsk,n1400_pure,n1418_pure] <;> rfl
def n1420 : Prim := .pair n110 n1419
theorem n1420_pure : n1420.noAsk=true := by simp only [n1420,Prim.noAsk,n110_pure,n1419_pure] <;> rfl
def n1421 : Prim := .comp n1 n1420
theorem n1421_pure : n1421.noAsk=true := by simp only [n1421,Prim.noAsk,n1_pure,n1420_pure] <;> rfl
def n1422 : Prim := .pair n1065 n1421
theorem n1422_pure : n1422.noAsk=true := by simp only [n1422,Prim.noAsk,n1065_pure,n1421_pure] <;> rfl
def n1423 : Prim := .pair n379 n1422
theorem n1423_pure : n1423.noAsk=true := by simp only [n1423,Prim.noAsk,n379_pure,n1422_pure] <;> rfl
def n1424 : Prim := .comp n1 n1423
theorem n1424_pure : n1424.noAsk=true := by simp only [n1424,Prim.noAsk,n1_pure,n1423_pure] <;> rfl
def n1425 : Prim := .pair n1045 n1086
theorem n1425_pure : n1425.noAsk=true := by simp only [n1425,Prim.noAsk,n1045_pure,n1086_pure] <;> rfl
def n1426 : Prim := .pair n379 n1425
theorem n1426_pure : n1426.noAsk=true := by simp only [n1426,Prim.noAsk,n379_pure,n1425_pure] <;> rfl
def n1427 : Prim := .comp n1 n1426
theorem n1427_pure : n1427.noAsk=true := by simp only [n1427,Prim.noAsk,n1_pure,n1426_pure] <;> rfl
def n1428 : Prim := .pair n1427 n1038
theorem n1428_pure : n1428.noAsk=true := by simp only [n1428,Prim.noAsk,n1427_pure,n1038_pure] <;> rfl
def n1429 : Prim := .pair n110 n1428
theorem n1429_pure : n1429.noAsk=true := by simp only [n1429,Prim.noAsk,n110_pure,n1428_pure] <;> rfl
def n1430 : Prim := .comp n1 n1429
theorem n1430_pure : n1430.noAsk=true := by simp only [n1430,Prim.noAsk,n1_pure,n1429_pure] <;> rfl
def n1431 : Prim := .pair n1148 n1430
theorem n1431_pure : n1431.noAsk=true := by simp only [n1431,Prim.noAsk,n1148_pure,n1430_pure] <;> rfl
def n1432 : Prim := .pair n110 n1431
theorem n1432_pure : n1432.noAsk=true := by simp only [n1432,Prim.noAsk,n110_pure,n1431_pure] <;> rfl
def n1433 : Prim := .comp n1 n1432
theorem n1433_pure : n1433.noAsk=true := by simp only [n1433,Prim.noAsk,n1_pure,n1432_pure] <;> rfl
def n1434 : Prim := .pair n1038 n1433
theorem n1434_pure : n1434.noAsk=true := by simp only [n1434,Prim.noAsk,n1038_pure,n1433_pure] <;> rfl
def n1435 : Prim := .pair n110 n1434
theorem n1435_pure : n1435.noAsk=true := by simp only [n1435,Prim.noAsk,n110_pure,n1434_pure] <;> rfl
def n1436 : Prim := .comp n1 n1435
theorem n1436_pure : n1436.noAsk=true := by simp only [n1436,Prim.noAsk,n1_pure,n1435_pure] <;> rfl
def n1437 : Prim := .pair n1436 n1045
theorem n1437_pure : n1437.noAsk=true := by simp only [n1437,Prim.noAsk,n1436_pure,n1045_pure] <;> rfl
def n1438 : Prim := .pair n379 n1437
theorem n1438_pure : n1438.noAsk=true := by simp only [n1438,Prim.noAsk,n379_pure,n1437_pure] <;> rfl
def n1439 : Prim := .comp n1 n1438
theorem n1439_pure : n1439.noAsk=true := by simp only [n1439,Prim.noAsk,n1_pure,n1438_pure] <;> rfl
def n1440 : Prim := .pair n1038 n1439
theorem n1440_pure : n1440.noAsk=true := by simp only [n1440,Prim.noAsk,n1038_pure,n1439_pure] <;> rfl
def n1441 : Prim := .pair n114 n1440
theorem n1441_pure : n1441.noAsk=true := by simp only [n1441,Prim.noAsk,n114_pure,n1440_pure] <;> rfl
def n1442 : Prim := .comp n1 n1441
theorem n1442_pure : n1442.noAsk=true := by simp only [n1442,Prim.noAsk,n1_pure,n1441_pure] <;> rfl
def n1443 : Prim := .pair n1050 n1038
theorem n1443_pure : n1443.noAsk=true := by simp only [n1443,Prim.noAsk,n1050_pure,n1038_pure] <;> rfl
def n1444 : Prim := .pair n110 n1443
theorem n1444_pure : n1444.noAsk=true := by simp only [n1444,Prim.noAsk,n110_pure,n1443_pure] <;> rfl
def n1445 : Prim := .comp n1 n1444
theorem n1445_pure : n1445.noAsk=true := by simp only [n1445,Prim.noAsk,n1_pure,n1444_pure] <;> rfl
def n1446 : Prim := .pair n1034 n1445
theorem n1446_pure : n1446.noAsk=true := by simp only [n1446,Prim.noAsk,n1034_pure,n1445_pure] <;> rfl
def n1447 : Prim := .pair n379 n1446
theorem n1447_pure : n1447.noAsk=true := by simp only [n1447,Prim.noAsk,n379_pure,n1446_pure] <;> rfl
def n1448 : Prim := .comp n1 n1447
theorem n1448_pure : n1448.noAsk=true := by simp only [n1448,Prim.noAsk,n1_pure,n1447_pure] <;> rfl
def n1449 : Prim := .pair n1448 n1041
theorem n1449_pure : n1449.noAsk=true := by simp only [n1449,Prim.noAsk,n1448_pure,n1041_pure] <;> rfl
def n1450 : Prim := .pair n110 n1449
theorem n1450_pure : n1450.noAsk=true := by simp only [n1450,Prim.noAsk,n110_pure,n1449_pure] <;> rfl
def n1451 : Prim := .comp n1 n1450
theorem n1451_pure : n1451.noAsk=true := by simp only [n1451,Prim.noAsk,n1_pure,n1450_pure] <;> rfl
def n1452 : Prim := .pair n1275 n1191
theorem n1452_pure : n1452.noAsk=true := by simp only [n1452,Prim.noAsk,n1275_pure,n1191_pure] <;> rfl
def n1453 : Prim := .pair n379 n1452
theorem n1453_pure : n1453.noAsk=true := by simp only [n1453,Prim.noAsk,n379_pure,n1452_pure] <;> rfl
def n1454 : Prim := .comp n1 n1453
theorem n1454_pure : n1454.noAsk=true := by simp only [n1454,Prim.noAsk,n1_pure,n1453_pure] <;> rfl
def n1455 : Prim := .pair n1197 n1454
theorem n1455_pure : n1455.noAsk=true := by simp only [n1455,Prim.noAsk,n1197_pure,n1454_pure] <;> rfl
def n1456 : Prim := .pair n379 n1455
theorem n1456_pure : n1456.noAsk=true := by simp only [n1456,Prim.noAsk,n379_pure,n1455_pure] <;> rfl
def n1457 : Prim := .comp n1 n1456
theorem n1457_pure : n1457.noAsk=true := by simp only [n1457,Prim.noAsk,n1_pure,n1456_pure] <;> rfl
def n1458 : Prim := .pair n1047 n1457
theorem n1458_pure : n1458.noAsk=true := by simp only [n1458,Prim.noAsk,n1047_pure,n1457_pure] <;> rfl
def n1459 : Prim := .pair n379 n1458
theorem n1459_pure : n1459.noAsk=true := by simp only [n1459,Prim.noAsk,n379_pure,n1458_pure] <;> rfl
def n1460 : Prim := .comp n1 n1459
theorem n1460_pure : n1460.noAsk=true := by simp only [n1460,Prim.noAsk,n1_pure,n1459_pure] <;> rfl
def n1461 : Prim := .pair n1045 n1460
theorem n1461_pure : n1461.noAsk=true := by simp only [n1461,Prim.noAsk,n1045_pure,n1460_pure] <;> rfl
def n1462 : Prim := .pair n379 n1461
theorem n1462_pure : n1462.noAsk=true := by simp only [n1462,Prim.noAsk,n379_pure,n1461_pure] <;> rfl
def n1463 : Prim := .comp n1 n1462
theorem n1463_pure : n1463.noAsk=true := by simp only [n1463,Prim.noAsk,n1_pure,n1462_pure] <;> rfl
def n1464 : Prim := .pair n1047 n1460
theorem n1464_pure : n1464.noAsk=true := by simp only [n1464,Prim.noAsk,n1047_pure,n1460_pure] <;> rfl
def n1465 : Prim := .pair n379 n1464
theorem n1465_pure : n1465.noAsk=true := by simp only [n1465,Prim.noAsk,n379_pure,n1464_pure] <;> rfl
def n1466 : Prim := .comp n1 n1465
theorem n1466_pure : n1466.noAsk=true := by simp only [n1466,Prim.noAsk,n1_pure,n1465_pure] <;> rfl
def n1467 : Prim := .pair n1200 n1191
theorem n1467_pure : n1467.noAsk=true := by simp only [n1467,Prim.noAsk,n1200_pure,n1191_pure] <;> rfl
def n1468 : Prim := .pair n379 n1467
theorem n1468_pure : n1468.noAsk=true := by simp only [n1468,Prim.noAsk,n379_pure,n1467_pure] <;> rfl
def n1469 : Prim := .comp n1 n1468
theorem n1469_pure : n1469.noAsk=true := by simp only [n1469,Prim.noAsk,n1_pure,n1468_pure] <;> rfl
def n1470 : Prim := .pair n1466 n1469
theorem n1470_pure : n1470.noAsk=true := by simp only [n1470,Prim.noAsk,n1466_pure,n1469_pure] <;> rfl
def n1471 : Prim := .pair n110 n1470
theorem n1471_pure : n1471.noAsk=true := by simp only [n1471,Prim.noAsk,n110_pure,n1470_pure] <;> rfl
def n1472 : Prim := .comp n1 n1471
theorem n1472_pure : n1472.noAsk=true := by simp only [n1472,Prim.noAsk,n1_pure,n1471_pure] <;> rfl
def n1473 : Prim := .pair n1034 n1472
theorem n1473_pure : n1473.noAsk=true := by simp only [n1473,Prim.noAsk,n1034_pure,n1472_pure] <;> rfl
def n1474 : Prim := .pair n379 n1473
theorem n1474_pure : n1474.noAsk=true := by simp only [n1474,Prim.noAsk,n379_pure,n1473_pure] <;> rfl
def n1475 : Prim := .comp n1 n1474
theorem n1475_pure : n1475.noAsk=true := by simp only [n1475,Prim.noAsk,n1_pure,n1474_pure] <;> rfl
def n1476 : Prim := .pair n1463 n1475
theorem n1476_pure : n1476.noAsk=true := by simp only [n1476,Prim.noAsk,n1463_pure,n1475_pure] <;> rfl
def n1477 : Prim := .pair n110 n1476
theorem n1477_pure : n1477.noAsk=true := by simp only [n1477,Prim.noAsk,n110_pure,n1476_pure] <;> rfl
def n1478 : Prim := .comp n1 n1477
theorem n1478_pure : n1478.noAsk=true := by simp only [n1478,Prim.noAsk,n1_pure,n1477_pure] <;> rfl
def n1479 : Prim := .pair n1034 n1478
theorem n1479_pure : n1479.noAsk=true := by simp only [n1479,Prim.noAsk,n1034_pure,n1478_pure] <;> rfl
def n1480 : Prim := .pair n379 n1479
theorem n1480_pure : n1480.noAsk=true := by simp only [n1480,Prim.noAsk,n379_pure,n1479_pure] <;> rfl
def n1481 : Prim := .comp n1 n1480
theorem n1481_pure : n1481.noAsk=true := by simp only [n1481,Prim.noAsk,n1_pure,n1480_pure] <;> rfl
def n1482 : Prim := .pair n1481 n1045
theorem n1482_pure : n1482.noAsk=true := by simp only [n1482,Prim.noAsk,n1481_pure,n1045_pure] <;> rfl
def n1483 : Prim := .pair n379 n1482
theorem n1483_pure : n1483.noAsk=true := by simp only [n1483,Prim.noAsk,n379_pure,n1482_pure] <;> rfl
def n1484 : Prim := .comp n1 n1483
theorem n1484_pure : n1484.noAsk=true := by simp only [n1484,Prim.noAsk,n1_pure,n1483_pure] <;> rfl
def n1485 : Prim := .pair n1038 n1484
theorem n1485_pure : n1485.noAsk=true := by simp only [n1485,Prim.noAsk,n1038_pure,n1484_pure] <;> rfl
def n1486 : Prim := .pair n114 n1485
theorem n1486_pure : n1486.noAsk=true := by simp only [n1486,Prim.noAsk,n114_pure,n1485_pure] <;> rfl
def n1487 : Prim := .comp n1 n1486
theorem n1487_pure : n1487.noAsk=true := by simp only [n1487,Prim.noAsk,n1_pure,n1486_pure] <;> rfl
def n1488 : Prim := .pair n1041 n1370
theorem n1488_pure : n1488.noAsk=true := by simp only [n1488,Prim.noAsk,n1041_pure,n1370_pure] <;> rfl
def n1489 : Prim := .pair n110 n1488
theorem n1489_pure : n1489.noAsk=true := by simp only [n1489,Prim.noAsk,n110_pure,n1488_pure] <;> rfl
def n1490 : Prim := .comp n1 n1489
theorem n1490_pure : n1490.noAsk=true := by simp only [n1490,Prim.noAsk,n1_pure,n1489_pure] <;> rfl
def n1491 : Prim := .pair n1045 n1457
theorem n1491_pure : n1491.noAsk=true := by simp only [n1491,Prim.noAsk,n1045_pure,n1457_pure] <;> rfl
def n1492 : Prim := .pair n379 n1491
theorem n1492_pure : n1492.noAsk=true := by simp only [n1492,Prim.noAsk,n379_pure,n1491_pure] <;> rfl
def n1493 : Prim := .comp n1 n1492
theorem n1493_pure : n1493.noAsk=true := by simp only [n1493,Prim.noAsk,n1_pure,n1492_pure] <;> rfl
def n1494 : Prim := .pair n1490 n1493
theorem n1494_pure : n1494.noAsk=true := by simp only [n1494,Prim.noAsk,n1490_pure,n1493_pure] <;> rfl
def n1495 : Prim := .pair n110 n1494
theorem n1495_pure : n1495.noAsk=true := by simp only [n1495,Prim.noAsk,n110_pure,n1494_pure] <;> rfl
def n1496 : Prim := .comp n1 n1495
theorem n1496_pure : n1496.noAsk=true := by simp only [n1496,Prim.noAsk,n1_pure,n1495_pure] <;> rfl
def n1497 : Prim := .pair n1368 n1496
theorem n1497_pure : n1497.noAsk=true := by simp only [n1497,Prim.noAsk,n1368_pure,n1496_pure] <;> rfl
def n1498 : Prim := .pair n379 n1497
theorem n1498_pure : n1498.noAsk=true := by simp only [n1498,Prim.noAsk,n379_pure,n1497_pure] <;> rfl
def n1499 : Prim := .comp n1 n1498
theorem n1499_pure : n1499.noAsk=true := by simp only [n1499,Prim.noAsk,n1_pure,n1498_pure] <;> rfl
def n1500 : Prim := .pair n1056 n1499
theorem n1500_pure : n1500.noAsk=true := by simp only [n1500,Prim.noAsk,n1056_pure,n1499_pure] <;> rfl
def n1501 : Prim := .pair n379 n1500
theorem n1501_pure : n1501.noAsk=true := by simp only [n1501,Prim.noAsk,n379_pure,n1500_pure] <;> rfl
def n1502 : Prim := .comp n1 n1501
theorem n1502_pure : n1502.noAsk=true := by simp only [n1502,Prim.noAsk,n1_pure,n1501_pure] <;> rfl
def n1503 : Prim := .pair n1080 n1502
theorem n1503_pure : n1503.noAsk=true := by simp only [n1503,Prim.noAsk,n1080_pure,n1502_pure] <;> rfl
def n1504 : Prim := .pair n379 n1503
theorem n1504_pure : n1504.noAsk=true := by simp only [n1504,Prim.noAsk,n379_pure,n1503_pure] <;> rfl
def n1505 : Prim := .comp n1 n1504
theorem n1505_pure : n1505.noAsk=true := by simp only [n1505,Prim.noAsk,n1_pure,n1504_pure] <;> rfl
def n1506 : Prim := .pair n1370 n1041
theorem n1506_pure : n1506.noAsk=true := by simp only [n1506,Prim.noAsk,n1370_pure,n1041_pure] <;> rfl
def n1507 : Prim := .pair n110 n1506
theorem n1507_pure : n1507.noAsk=true := by simp only [n1507,Prim.noAsk,n110_pure,n1506_pure] <;> rfl
def n1508 : Prim := .comp n1 n1507
theorem n1508_pure : n1508.noAsk=true := by simp only [n1508,Prim.noAsk,n1_pure,n1507_pure] <;> rfl
def n1509 : Prim := .pair n1493 n1508
theorem n1509_pure : n1509.noAsk=true := by simp only [n1509,Prim.noAsk,n1493_pure,n1508_pure] <;> rfl
def n1510 : Prim := .pair n110 n1509
theorem n1510_pure : n1510.noAsk=true := by simp only [n1510,Prim.noAsk,n110_pure,n1509_pure] <;> rfl
def n1511 : Prim := .comp n1 n1510
theorem n1511_pure : n1511.noAsk=true := by simp only [n1511,Prim.noAsk,n1_pure,n1510_pure] <;> rfl
def n1512 : Prim := .pair n1368 n1511
theorem n1512_pure : n1512.noAsk=true := by simp only [n1512,Prim.noAsk,n1368_pure,n1511_pure] <;> rfl
def n1513 : Prim := .pair n379 n1512
theorem n1513_pure : n1513.noAsk=true := by simp only [n1513,Prim.noAsk,n379_pure,n1512_pure] <;> rfl
def n1514 : Prim := .comp n1 n1513
theorem n1514_pure : n1514.noAsk=true := by simp only [n1514,Prim.noAsk,n1_pure,n1513_pure] <;> rfl
def n1515 : Prim := .pair n1056 n1514
theorem n1515_pure : n1515.noAsk=true := by simp only [n1515,Prim.noAsk,n1056_pure,n1514_pure] <;> rfl
def n1516 : Prim := .pair n379 n1515
theorem n1516_pure : n1516.noAsk=true := by simp only [n1516,Prim.noAsk,n379_pure,n1515_pure] <;> rfl
def n1517 : Prim := .comp n1 n1516
theorem n1517_pure : n1517.noAsk=true := by simp only [n1517,Prim.noAsk,n1_pure,n1516_pure] <;> rfl
def n1518 : Prim := .pair n1080 n1517
theorem n1518_pure : n1518.noAsk=true := by simp only [n1518,Prim.noAsk,n1080_pure,n1517_pure] <;> rfl
def n1519 : Prim := .pair n379 n1518
theorem n1519_pure : n1519.noAsk=true := by simp only [n1519,Prim.noAsk,n379_pure,n1518_pure] <;> rfl
def n1520 : Prim := .comp n1 n1519
theorem n1520_pure : n1520.noAsk=true := by simp only [n1520,Prim.noAsk,n1_pure,n1519_pure] <;> rfl
def n1521 : Prim := .pair n1505 n1520
theorem n1521_pure : n1521.noAsk=true := by simp only [n1521,Prim.noAsk,n1505_pure,n1520_pure] <;> rfl
def n1522 : Prim := .pair n110 n1521
theorem n1522_pure : n1522.noAsk=true := by simp only [n1522,Prim.noAsk,n110_pure,n1521_pure] <;> rfl
def n1523 : Prim := .comp n1 n1522
theorem n1523_pure : n1523.noAsk=true := by simp only [n1523,Prim.noAsk,n1_pure,n1522_pure] <;> rfl
def n1524 : Prim := .pair n1074 n1523
theorem n1524_pure : n1524.noAsk=true := by simp only [n1524,Prim.noAsk,n1074_pure,n1523_pure] <;> rfl
def n1525 : Prim := .pair n379 n1524
theorem n1525_pure : n1525.noAsk=true := by simp only [n1525,Prim.noAsk,n379_pure,n1524_pure] <;> rfl
def n1526 : Prim := .comp n1 n1525
theorem n1526_pure : n1526.noAsk=true := by simp only [n1526,Prim.noAsk,n1_pure,n1525_pure] <;> rfl
def n1527 : Prim := .pair n1080 n1526
theorem n1527_pure : n1527.noAsk=true := by simp only [n1527,Prim.noAsk,n1080_pure,n1526_pure] <;> rfl
def n1528 : Prim := .pair n379 n1527
theorem n1528_pure : n1528.noAsk=true := by simp only [n1528,Prim.noAsk,n379_pure,n1527_pure] <;> rfl
def n1529 : Prim := .comp n1 n1528
theorem n1529_pure : n1529.noAsk=true := by simp only [n1529,Prim.noAsk,n1_pure,n1528_pure] <;> rfl
def n1530 : Prim := .pair n1050 n1529
theorem n1530_pure : n1530.noAsk=true := by simp only [n1530,Prim.noAsk,n1050_pure,n1529_pure] <;> rfl
def n1531 : Prim := .pair n110 n1530
theorem n1531_pure : n1531.noAsk=true := by simp only [n1531,Prim.noAsk,n110_pure,n1530_pure] <;> rfl
def n1532 : Prim := .comp n1 n1531
theorem n1532_pure : n1532.noAsk=true := by simp only [n1532,Prim.noAsk,n1_pure,n1531_pure] <;> rfl
def n1533 : Prim := .pair n1487 n1532
theorem n1533_pure : n1533.noAsk=true := by simp only [n1533,Prim.noAsk,n1487_pure,n1532_pure] <;> rfl
def n1534 : Prim := .pair n379 n1533
theorem n1534_pure : n1534.noAsk=true := by simp only [n1534,Prim.noAsk,n379_pure,n1533_pure] <;> rfl
def n1535 : Prim := .comp n1 n1534
theorem n1535_pure : n1535.noAsk=true := by simp only [n1535,Prim.noAsk,n1_pure,n1534_pure] <;> rfl
def n1536 : Prim := .pair n1460 n1469
theorem n1536_pure : n1536.noAsk=true := by simp only [n1536,Prim.noAsk,n1460_pure,n1469_pure] <;> rfl
def n1537 : Prim := .pair n110 n1536
theorem n1537_pure : n1537.noAsk=true := by simp only [n1537,Prim.noAsk,n110_pure,n1536_pure] <;> rfl
def n1538 : Prim := .comp n1 n1537
theorem n1538_pure : n1538.noAsk=true := by simp only [n1538,Prim.noAsk,n1_pure,n1537_pure] <;> rfl
def n1539 : Prim := .pair n1034 n1538
theorem n1539_pure : n1539.noAsk=true := by simp only [n1539,Prim.noAsk,n1034_pure,n1538_pure] <;> rfl
def n1540 : Prim := .pair n379 n1539
theorem n1540_pure : n1540.noAsk=true := by simp only [n1540,Prim.noAsk,n379_pure,n1539_pure] <;> rfl
def n1541 : Prim := .comp n1 n1540
theorem n1541_pure : n1541.noAsk=true := by simp only [n1541,Prim.noAsk,n1_pure,n1540_pure] <;> rfl
def n1542 : Prim := .pair n1541 n1045
theorem n1542_pure : n1542.noAsk=true := by simp only [n1542,Prim.noAsk,n1541_pure,n1045_pure] <;> rfl
def n1543 : Prim := .pair n379 n1542
theorem n1543_pure : n1543.noAsk=true := by simp only [n1543,Prim.noAsk,n379_pure,n1542_pure] <;> rfl
def n1544 : Prim := .comp n1 n1543
theorem n1544_pure : n1544.noAsk=true := by simp only [n1544,Prim.noAsk,n1_pure,n1543_pure] <;> rfl
def n1545 : Prim := .pair n1038 n1544
theorem n1545_pure : n1545.noAsk=true := by simp only [n1545,Prim.noAsk,n1038_pure,n1544_pure] <;> rfl
def n1546 : Prim := .pair n114 n1545
theorem n1546_pure : n1546.noAsk=true := by simp only [n1546,Prim.noAsk,n114_pure,n1545_pure] <;> rfl
def n1547 : Prim := .comp n1 n1546
theorem n1547_pure : n1547.noAsk=true := by simp only [n1547,Prim.noAsk,n1_pure,n1546_pure] <;> rfl
def n1548 : Prim := .pair n1370 n1370
theorem n1548_pure : n1548.noAsk=true := by simp only [n1548,Prim.noAsk,n1370_pure,n1370_pure] <;> rfl
def n1549 : Prim := .pair n110 n1548
theorem n1549_pure : n1549.noAsk=true := by simp only [n1549,Prim.noAsk,n110_pure,n1548_pure] <;> rfl
def n1550 : Prim := .comp n1 n1549
theorem n1550_pure : n1550.noAsk=true := by simp only [n1550,Prim.noAsk,n1_pure,n1549_pure] <;> rfl
def n1551 : Prim := .pair n1493 n1550
theorem n1551_pure : n1551.noAsk=true := by simp only [n1551,Prim.noAsk,n1493_pure,n1550_pure] <;> rfl
def n1552 : Prim := .pair n110 n1551
theorem n1552_pure : n1552.noAsk=true := by simp only [n1552,Prim.noAsk,n110_pure,n1551_pure] <;> rfl
def n1553 : Prim := .comp n1 n1552
theorem n1553_pure : n1553.noAsk=true := by simp only [n1553,Prim.noAsk,n1_pure,n1552_pure] <;> rfl
def n1554 : Prim := .pair n1368 n1553
theorem n1554_pure : n1554.noAsk=true := by simp only [n1554,Prim.noAsk,n1368_pure,n1553_pure] <;> rfl
def n1555 : Prim := .pair n379 n1554
theorem n1555_pure : n1555.noAsk=true := by simp only [n1555,Prim.noAsk,n379_pure,n1554_pure] <;> rfl
def n1556 : Prim := .comp n1 n1555
theorem n1556_pure : n1556.noAsk=true := by simp only [n1556,Prim.noAsk,n1_pure,n1555_pure] <;> rfl
def n1557 : Prim := .pair n1550 n1493
theorem n1557_pure : n1557.noAsk=true := by simp only [n1557,Prim.noAsk,n1550_pure,n1493_pure] <;> rfl
def n1558 : Prim := .pair n110 n1557
theorem n1558_pure : n1558.noAsk=true := by simp only [n1558,Prim.noAsk,n110_pure,n1557_pure] <;> rfl
def n1559 : Prim := .comp n1 n1558
theorem n1559_pure : n1559.noAsk=true := by simp only [n1559,Prim.noAsk,n1_pure,n1558_pure] <;> rfl
def n1560 : Prim := .pair n1368 n1559
theorem n1560_pure : n1560.noAsk=true := by simp only [n1560,Prim.noAsk,n1368_pure,n1559_pure] <;> rfl
def n1561 : Prim := .pair n379 n1560
theorem n1561_pure : n1561.noAsk=true := by simp only [n1561,Prim.noAsk,n379_pure,n1560_pure] <;> rfl
def n1562 : Prim := .comp n1 n1561
theorem n1562_pure : n1562.noAsk=true := by simp only [n1562,Prim.noAsk,n1_pure,n1561_pure] <;> rfl
def n1563 : Prim := .pair n1556 n1562
theorem n1563_pure : n1563.noAsk=true := by simp only [n1563,Prim.noAsk,n1556_pure,n1562_pure] <;> rfl
def n1564 : Prim := .pair n110 n1563
theorem n1564_pure : n1564.noAsk=true := by simp only [n1564,Prim.noAsk,n110_pure,n1563_pure] <;> rfl
def n1565 : Prim := .comp n1 n1564
theorem n1565_pure : n1565.noAsk=true := by simp only [n1565,Prim.noAsk,n1_pure,n1564_pure] <;> rfl
def n1566 : Prim := .pair n1065 n1565
theorem n1566_pure : n1566.noAsk=true := by simp only [n1566,Prim.noAsk,n1065_pure,n1565_pure] <;> rfl
def n1567 : Prim := .pair n379 n1566
theorem n1567_pure : n1567.noAsk=true := by simp only [n1567,Prim.noAsk,n379_pure,n1566_pure] <;> rfl
def n1568 : Prim := .comp n1 n1567
theorem n1568_pure : n1568.noAsk=true := by simp only [n1568,Prim.noAsk,n1_pure,n1567_pure] <;> rfl
def n1569 : Prim := .pair n1056 n1568
theorem n1569_pure : n1569.noAsk=true := by simp only [n1569,Prim.noAsk,n1056_pure,n1568_pure] <;> rfl
def n1570 : Prim := .pair n379 n1569
theorem n1570_pure : n1570.noAsk=true := by simp only [n1570,Prim.noAsk,n379_pure,n1569_pure] <;> rfl
def n1571 : Prim := .comp n1 n1570
theorem n1571_pure : n1571.noAsk=true := by simp only [n1571,Prim.noAsk,n1_pure,n1570_pure] <;> rfl
def n1572 : Prim := .pair n1080 n1571
theorem n1572_pure : n1572.noAsk=true := by simp only [n1572,Prim.noAsk,n1080_pure,n1571_pure] <;> rfl
def n1573 : Prim := .pair n379 n1572
theorem n1573_pure : n1573.noAsk=true := by simp only [n1573,Prim.noAsk,n379_pure,n1572_pure] <;> rfl
def n1574 : Prim := .comp n1 n1573
theorem n1574_pure : n1574.noAsk=true := by simp only [n1574,Prim.noAsk,n1_pure,n1573_pure] <;> rfl
def n1575 : Prim := .pair n1050 n1574
theorem n1575_pure : n1575.noAsk=true := by simp only [n1575,Prim.noAsk,n1050_pure,n1574_pure] <;> rfl
def n1576 : Prim := .pair n110 n1575
theorem n1576_pure : n1576.noAsk=true := by simp only [n1576,Prim.noAsk,n110_pure,n1575_pure] <;> rfl
def n1577 : Prim := .comp n1 n1576
theorem n1577_pure : n1577.noAsk=true := by simp only [n1577,Prim.noAsk,n1_pure,n1576_pure] <;> rfl
def n1578 : Prim := .pair n1547 n1577
theorem n1578_pure : n1578.noAsk=true := by simp only [n1578,Prim.noAsk,n1547_pure,n1577_pure] <;> rfl
def n1579 : Prim := .pair n379 n1578
theorem n1579_pure : n1579.noAsk=true := by simp only [n1579,Prim.noAsk,n379_pure,n1578_pure] <;> rfl
def n1580 : Prim := .comp n1 n1579
theorem n1580_pure : n1580.noAsk=true := by simp only [n1580,Prim.noAsk,n1_pure,n1579_pure] <;> rfl
def n1581 : Prim := .pair n1469 n1045
theorem n1581_pure : n1581.noAsk=true := by simp only [n1581,Prim.noAsk,n1469_pure,n1045_pure] <;> rfl
def n1582 : Prim := .pair n379 n1581
theorem n1582_pure : n1582.noAsk=true := by simp only [n1582,Prim.noAsk,n379_pure,n1581_pure] <;> rfl
def n1583 : Prim := .comp n1 n1582
theorem n1583_pure : n1583.noAsk=true := by simp only [n1583,Prim.noAsk,n1_pure,n1582_pure] <;> rfl
def n1584 : Prim := .pair n1038 n1583
theorem n1584_pure : n1584.noAsk=true := by simp only [n1584,Prim.noAsk,n1038_pure,n1583_pure] <;> rfl
def n1585 : Prim := .pair n114 n1584
theorem n1585_pure : n1585.noAsk=true := by simp only [n1585,Prim.noAsk,n114_pure,n1584_pure] <;> rfl
def n1586 : Prim := .comp n1 n1585
theorem n1586_pure : n1586.noAsk=true := by simp only [n1586,Prim.noAsk,n1_pure,n1585_pure] <;> rfl
def n1587 : Prim := .pair n1056 n1571
theorem n1587_pure : n1587.noAsk=true := by simp only [n1587,Prim.noAsk,n1056_pure,n1571_pure] <;> rfl
def n1588 : Prim := .pair n379 n1587
theorem n1588_pure : n1588.noAsk=true := by simp only [n1588,Prim.noAsk,n379_pure,n1587_pure] <;> rfl
def n1589 : Prim := .comp n1 n1588
theorem n1589_pure : n1589.noAsk=true := by simp only [n1589,Prim.noAsk,n1_pure,n1588_pure] <;> rfl
def n1590 : Prim := .pair n1080 n1589
theorem n1590_pure : n1590.noAsk=true := by simp only [n1590,Prim.noAsk,n1080_pure,n1589_pure] <;> rfl
def n1591 : Prim := .pair n379 n1590
theorem n1591_pure : n1591.noAsk=true := by simp only [n1591,Prim.noAsk,n379_pure,n1590_pure] <;> rfl
def n1592 : Prim := .comp n1 n1591
theorem n1592_pure : n1592.noAsk=true := by simp only [n1592,Prim.noAsk,n1_pure,n1591_pure] <;> rfl
def n1593 : Prim := .pair n1050 n1592
theorem n1593_pure : n1593.noAsk=true := by simp only [n1593,Prim.noAsk,n1050_pure,n1592_pure] <;> rfl
def n1594 : Prim := .pair n110 n1593
theorem n1594_pure : n1594.noAsk=true := by simp only [n1594,Prim.noAsk,n110_pure,n1593_pure] <;> rfl
def n1595 : Prim := .comp n1 n1594
theorem n1595_pure : n1595.noAsk=true := by simp only [n1595,Prim.noAsk,n1_pure,n1594_pure] <;> rfl
def n1596 : Prim := .pair n1586 n1595
theorem n1596_pure : n1596.noAsk=true := by simp only [n1596,Prim.noAsk,n1586_pure,n1595_pure] <;> rfl
def n1597 : Prim := .pair n379 n1596
theorem n1597_pure : n1597.noAsk=true := by simp only [n1597,Prim.noAsk,n379_pure,n1596_pure] <;> rfl
def n1598 : Prim := .comp n1 n1597
theorem n1598_pure : n1598.noAsk=true := by simp only [n1598,Prim.noAsk,n1_pure,n1597_pure] <;> rfl
def n1599 : Prim := .pair n1580 n1598
theorem n1599_pure : n1599.noAsk=true := by simp only [n1599,Prim.noAsk,n1580_pure,n1598_pure] <;> rfl
def n1600 : Prim := .pair n110 n1599
theorem n1600_pure : n1600.noAsk=true := by simp only [n1600,Prim.noAsk,n110_pure,n1599_pure] <;> rfl
def n1601 : Prim := .comp n1 n1600
theorem n1601_pure : n1601.noAsk=true := by simp only [n1601,Prim.noAsk,n1_pure,n1600_pure] <;> rfl
def n1602 : Prim := .pair n1065 n1601
theorem n1602_pure : n1602.noAsk=true := by simp only [n1602,Prim.noAsk,n1065_pure,n1601_pure] <;> rfl
def n1603 : Prim := .pair n379 n1602
theorem n1603_pure : n1603.noAsk=true := by simp only [n1603,Prim.noAsk,n379_pure,n1602_pure] <;> rfl
def n1604 : Prim := .comp n1 n1603
theorem n1604_pure : n1604.noAsk=true := by simp only [n1604,Prim.noAsk,n1_pure,n1603_pure] <;> rfl
def n1605 : Prim := .pair n1604 n1045
theorem n1605_pure : n1605.noAsk=true := by simp only [n1605,Prim.noAsk,n1604_pure,n1045_pure] <;> rfl
def n1606 : Prim := .pair n379 n1605
theorem n1606_pure : n1606.noAsk=true := by simp only [n1606,Prim.noAsk,n379_pure,n1605_pure] <;> rfl
def n1607 : Prim := .comp n1 n1606
theorem n1607_pure : n1607.noAsk=true := by simp only [n1607,Prim.noAsk,n1_pure,n1606_pure] <;> rfl
def n1608 : Prim := .pair n1038 n1607
theorem n1608_pure : n1608.noAsk=true := by simp only [n1608,Prim.noAsk,n1038_pure,n1607_pure] <;> rfl
def n1609 : Prim := .pair n114 n1608
theorem n1609_pure : n1609.noAsk=true := by simp only [n1609,Prim.noAsk,n114_pure,n1608_pure] <;> rfl
def n1610 : Prim := .comp n1 n1609
theorem n1610_pure : n1610.noAsk=true := by simp only [n1610,Prim.noAsk,n1_pure,n1609_pure] <;> rfl
def n1611 : Prim := .pair n1056 n1526
theorem n1611_pure : n1611.noAsk=true := by simp only [n1611,Prim.noAsk,n1056_pure,n1526_pure] <;> rfl
def n1612 : Prim := .pair n379 n1611
theorem n1612_pure : n1612.noAsk=true := by simp only [n1612,Prim.noAsk,n379_pure,n1611_pure] <;> rfl
def n1613 : Prim := .comp n1 n1612
theorem n1613_pure : n1613.noAsk=true := by simp only [n1613,Prim.noAsk,n1_pure,n1612_pure] <;> rfl
def n1614 : Prim := .pair n1080 n1613
theorem n1614_pure : n1614.noAsk=true := by simp only [n1614,Prim.noAsk,n1080_pure,n1613_pure] <;> rfl
def n1615 : Prim := .pair n379 n1614
theorem n1615_pure : n1615.noAsk=true := by simp only [n1615,Prim.noAsk,n379_pure,n1614_pure] <;> rfl
def n1616 : Prim := .comp n1 n1615
theorem n1616_pure : n1616.noAsk=true := by simp only [n1616,Prim.noAsk,n1_pure,n1615_pure] <;> rfl
def n1617 : Prim := .pair n1050 n1616
theorem n1617_pure : n1617.noAsk=true := by simp only [n1617,Prim.noAsk,n1050_pure,n1616_pure] <;> rfl
def n1618 : Prim := .pair n110 n1617
theorem n1618_pure : n1618.noAsk=true := by simp only [n1618,Prim.noAsk,n110_pure,n1617_pure] <;> rfl
def n1619 : Prim := .comp n1 n1618
theorem n1619_pure : n1619.noAsk=true := by simp only [n1619,Prim.noAsk,n1_pure,n1618_pure] <;> rfl
def n1620 : Prim := .pair n1610 n1619
theorem n1620_pure : n1620.noAsk=true := by simp only [n1620,Prim.noAsk,n1610_pure,n1619_pure] <;> rfl
def n1621 : Prim := .pair n379 n1620
theorem n1621_pure : n1621.noAsk=true := by simp only [n1621,Prim.noAsk,n379_pure,n1620_pure] <;> rfl
def n1622 : Prim := .comp n1 n1621
theorem n1622_pure : n1622.noAsk=true := by simp only [n1622,Prim.noAsk,n1_pure,n1621_pure] <;> rfl
def n1623 : Prim := .pair n1535 n1622
theorem n1623_pure : n1623.noAsk=true := by simp only [n1623,Prim.noAsk,n1535_pure,n1622_pure] <;> rfl
def n1624 : Prim := .pair n110 n1623
theorem n1624_pure : n1624.noAsk=true := by simp only [n1624,Prim.noAsk,n110_pure,n1623_pure] <;> rfl
def n1625 : Prim := .comp n1 n1624
theorem n1625_pure : n1625.noAsk=true := by simp only [n1625,Prim.noAsk,n1_pure,n1624_pure] <;> rfl
def n1626 : Prim := .pair n1065 n1625
theorem n1626_pure : n1626.noAsk=true := by simp only [n1626,Prim.noAsk,n1065_pure,n1625_pure] <;> rfl
def n1627 : Prim := .pair n379 n1626
theorem n1627_pure : n1627.noAsk=true := by simp only [n1627,Prim.noAsk,n379_pure,n1626_pure] <;> rfl
def n1628 : Prim := .comp n1 n1627
theorem n1628_pure : n1628.noAsk=true := by simp only [n1628,Prim.noAsk,n1_pure,n1627_pure] <;> rfl
def n1629 : Prim := .pair n1080 n1059
theorem n1629_pure : n1629.noAsk=true := by simp only [n1629,Prim.noAsk,n1080_pure,n1059_pure] <;> rfl
def n1630 : Prim := .pair n379 n1629
theorem n1630_pure : n1630.noAsk=true := by simp only [n1630,Prim.noAsk,n379_pure,n1629_pure] <;> rfl
def n1631 : Prim := .comp n1 n1630
theorem n1631_pure : n1631.noAsk=true := by simp only [n1631,Prim.noAsk,n1_pure,n1630_pure] <;> rfl
def n1632 : Prim := .pair n1080 n1454
theorem n1632_pure : n1632.noAsk=true := by simp only [n1632,Prim.noAsk,n1080_pure,n1454_pure] <;> rfl
def n1633 : Prim := .pair n379 n1632
theorem n1633_pure : n1633.noAsk=true := by simp only [n1633,Prim.noAsk,n379_pure,n1632_pure] <;> rfl
def n1634 : Prim := .comp n1 n1633
theorem n1634_pure : n1634.noAsk=true := by simp only [n1634,Prim.noAsk,n1_pure,n1633_pure] <;> rfl
def n1635 : Prim := .pair n1080 n1634
theorem n1635_pure : n1635.noAsk=true := by simp only [n1635,Prim.noAsk,n1080_pure,n1634_pure] <;> rfl
def n1636 : Prim := .pair n379 n1635
theorem n1636_pure : n1636.noAsk=true := by simp only [n1636,Prim.noAsk,n379_pure,n1635_pure] <;> rfl
def n1637 : Prim := .comp n1 n1636
theorem n1637_pure : n1637.noAsk=true := by simp only [n1637,Prim.noAsk,n1_pure,n1636_pure] <;> rfl
def n1638 : Prim := .pair n1038 n1370
theorem n1638_pure : n1638.noAsk=true := by simp only [n1638,Prim.noAsk,n1038_pure,n1370_pure] <;> rfl
def n1639 : Prim := .pair n110 n1638
theorem n1639_pure : n1639.noAsk=true := by simp only [n1639,Prim.noAsk,n110_pure,n1638_pure] <;> rfl
def n1640 : Prim := .comp n1 n1639
theorem n1640_pure : n1640.noAsk=true := by simp only [n1640,Prim.noAsk,n1_pure,n1639_pure] <;> rfl
def n1641 : Prim := .pair n1493 n1640
theorem n1641_pure : n1641.noAsk=true := by simp only [n1641,Prim.noAsk,n1493_pure,n1640_pure] <;> rfl
def n1642 : Prim := .pair n110 n1641
theorem n1642_pure : n1642.noAsk=true := by simp only [n1642,Prim.noAsk,n110_pure,n1641_pure] <;> rfl
def n1643 : Prim := .comp n1 n1642
theorem n1643_pure : n1643.noAsk=true := by simp only [n1643,Prim.noAsk,n1_pure,n1642_pure] <;> rfl
def n1644 : Prim := .pair n1368 n1643
theorem n1644_pure : n1644.noAsk=true := by simp only [n1644,Prim.noAsk,n1368_pure,n1643_pure] <;> rfl
def n1645 : Prim := .pair n379 n1644
theorem n1645_pure : n1645.noAsk=true := by simp only [n1645,Prim.noAsk,n379_pure,n1644_pure] <;> rfl
def n1646 : Prim := .comp n1 n1645
theorem n1646_pure : n1646.noAsk=true := by simp only [n1646,Prim.noAsk,n1_pure,n1645_pure] <;> rfl
def n1647 : Prim := .pair n1056 n1646
theorem n1647_pure : n1647.noAsk=true := by simp only [n1647,Prim.noAsk,n1056_pure,n1646_pure] <;> rfl
def n1648 : Prim := .pair n379 n1647
theorem n1648_pure : n1648.noAsk=true := by simp only [n1648,Prim.noAsk,n379_pure,n1647_pure] <;> rfl
def n1649 : Prim := .comp n1 n1648
theorem n1649_pure : n1649.noAsk=true := by simp only [n1649,Prim.noAsk,n1_pure,n1648_pure] <;> rfl
def n1650 : Prim := .pair n1080 n1649
theorem n1650_pure : n1650.noAsk=true := by simp only [n1650,Prim.noAsk,n1080_pure,n1649_pure] <;> rfl
def n1651 : Prim := .pair n379 n1650
theorem n1651_pure : n1651.noAsk=true := by simp only [n1651,Prim.noAsk,n379_pure,n1650_pure] <;> rfl
def n1652 : Prim := .comp n1 n1651
theorem n1652_pure : n1652.noAsk=true := by simp only [n1652,Prim.noAsk,n1_pure,n1651_pure] <;> rfl
def n1653 : Prim := .pair n1460 n1038
theorem n1653_pure : n1653.noAsk=true := by simp only [n1653,Prim.noAsk,n1460_pure,n1038_pure] <;> rfl
def n1654 : Prim := .pair n110 n1653
theorem n1654_pure : n1654.noAsk=true := by simp only [n1654,Prim.noAsk,n110_pure,n1653_pure] <;> rfl
def n1655 : Prim := .comp n1 n1654
theorem n1655_pure : n1655.noAsk=true := by simp only [n1655,Prim.noAsk,n1_pure,n1654_pure] <;> rfl
def n1656 : Prim := .pair n1368 n1655
theorem n1656_pure : n1656.noAsk=true := by simp only [n1656,Prim.noAsk,n1368_pure,n1655_pure] <;> rfl
def n1657 : Prim := .pair n379 n1656
theorem n1657_pure : n1657.noAsk=true := by simp only [n1657,Prim.noAsk,n379_pure,n1656_pure] <;> rfl
def n1658 : Prim := .comp n1 n1657
theorem n1658_pure : n1658.noAsk=true := by simp only [n1658,Prim.noAsk,n1_pure,n1657_pure] <;> rfl
def n1659 : Prim := .pair n1038 n1460
theorem n1659_pure : n1659.noAsk=true := by simp only [n1659,Prim.noAsk,n1038_pure,n1460_pure] <;> rfl
def n1660 : Prim := .pair n110 n1659
theorem n1660_pure : n1660.noAsk=true := by simp only [n1660,Prim.noAsk,n110_pure,n1659_pure] <;> rfl
def n1661 : Prim := .comp n1 n1660
theorem n1661_pure : n1661.noAsk=true := by simp only [n1661,Prim.noAsk,n1_pure,n1660_pure] <;> rfl
def n1662 : Prim := .pair n1368 n1661
theorem n1662_pure : n1662.noAsk=true := by simp only [n1662,Prim.noAsk,n1368_pure,n1661_pure] <;> rfl
def n1663 : Prim := .pair n379 n1662
theorem n1663_pure : n1663.noAsk=true := by simp only [n1663,Prim.noAsk,n379_pure,n1662_pure] <;> rfl
def n1664 : Prim := .comp n1 n1663
theorem n1664_pure : n1664.noAsk=true := by simp only [n1664,Prim.noAsk,n1_pure,n1663_pure] <;> rfl
def n1665 : Prim := .pair n1658 n1664
theorem n1665_pure : n1665.noAsk=true := by simp only [n1665,Prim.noAsk,n1658_pure,n1664_pure] <;> rfl
def n1666 : Prim := .pair n110 n1665
theorem n1666_pure : n1666.noAsk=true := by simp only [n1666,Prim.noAsk,n110_pure,n1665_pure] <;> rfl
def n1667 : Prim := .comp n1 n1666
theorem n1667_pure : n1667.noAsk=true := by simp only [n1667,Prim.noAsk,n1_pure,n1666_pure] <;> rfl
def n1668 : Prim := .pair n1065 n1667
theorem n1668_pure : n1668.noAsk=true := by simp only [n1668,Prim.noAsk,n1065_pure,n1667_pure] <;> rfl
def n1669 : Prim := .pair n379 n1668
theorem n1669_pure : n1669.noAsk=true := by simp only [n1669,Prim.noAsk,n379_pure,n1668_pure] <;> rfl
def n1670 : Prim := .comp n1 n1669
theorem n1670_pure : n1670.noAsk=true := by simp only [n1670,Prim.noAsk,n1_pure,n1669_pure] <;> rfl
def n1671 : Prim := .pair n1056 n1670
theorem n1671_pure : n1671.noAsk=true := by simp only [n1671,Prim.noAsk,n1056_pure,n1670_pure] <;> rfl
def n1672 : Prim := .pair n379 n1671
theorem n1672_pure : n1672.noAsk=true := by simp only [n1672,Prim.noAsk,n379_pure,n1671_pure] <;> rfl
def n1673 : Prim := .comp n1 n1672
theorem n1673_pure : n1673.noAsk=true := by simp only [n1673,Prim.noAsk,n1_pure,n1672_pure] <;> rfl
def n1674 : Prim := .pair n1080 n1673
theorem n1674_pure : n1674.noAsk=true := by simp only [n1674,Prim.noAsk,n1080_pure,n1673_pure] <;> rfl
def n1675 : Prim := .pair n379 n1674
theorem n1675_pure : n1675.noAsk=true := by simp only [n1675,Prim.noAsk,n379_pure,n1674_pure] <;> rfl
def n1676 : Prim := .comp n1 n1675
theorem n1676_pure : n1676.noAsk=true := by simp only [n1676,Prim.noAsk,n1_pure,n1675_pure] <;> rfl
def n1677 : Prim := .pair n1652 n1676
theorem n1677_pure : n1677.noAsk=true := by simp only [n1677,Prim.noAsk,n1652_pure,n1676_pure] <;> rfl
def n1678 : Prim := .pair n110 n1677
theorem n1678_pure : n1678.noAsk=true := by simp only [n1678,Prim.noAsk,n110_pure,n1677_pure] <;> rfl
def n1679 : Prim := .comp n1 n1678
theorem n1679_pure : n1679.noAsk=true := by simp only [n1679,Prim.noAsk,n1_pure,n1678_pure] <;> rfl
def n1680 : Prim := .pair n1074 n1679
theorem n1680_pure : n1680.noAsk=true := by simp only [n1680,Prim.noAsk,n1074_pure,n1679_pure] <;> rfl
def n1681 : Prim := .pair n379 n1680
theorem n1681_pure : n1681.noAsk=true := by simp only [n1681,Prim.noAsk,n379_pure,n1680_pure] <;> rfl
def n1682 : Prim := .comp n1 n1681
theorem n1682_pure : n1682.noAsk=true := by simp only [n1682,Prim.noAsk,n1_pure,n1681_pure] <;> rfl
def n1683 : Prim := .pair n1080 n1682
theorem n1683_pure : n1683.noAsk=true := by simp only [n1683,Prim.noAsk,n1080_pure,n1682_pure] <;> rfl
def n1684 : Prim := .pair n379 n1683
theorem n1684_pure : n1684.noAsk=true := by simp only [n1684,Prim.noAsk,n379_pure,n1683_pure] <;> rfl
def n1685 : Prim := .comp n1 n1684
theorem n1685_pure : n1685.noAsk=true := by simp only [n1685,Prim.noAsk,n1_pure,n1684_pure] <;> rfl
def n1686 : Prim := .pair n1529 n1574
theorem n1686_pure : n1686.noAsk=true := by simp only [n1686,Prim.noAsk,n1529_pure,n1574_pure] <;> rfl
def n1687 : Prim := .pair n110 n1686
theorem n1687_pure : n1687.noAsk=true := by simp only [n1687,Prim.noAsk,n110_pure,n1686_pure] <;> rfl
def n1688 : Prim := .comp n1 n1687
theorem n1688_pure : n1688.noAsk=true := by simp only [n1688,Prim.noAsk,n1_pure,n1687_pure] <;> rfl
def n1689 : Prim := .pair n1065 n1688
theorem n1689_pure : n1689.noAsk=true := by simp only [n1689,Prim.noAsk,n1065_pure,n1688_pure] <;> rfl
def n1690 : Prim := .pair n379 n1689
theorem n1690_pure : n1690.noAsk=true := by simp only [n1690,Prim.noAsk,n379_pure,n1689_pure] <;> rfl
def n1691 : Prim := .comp n1 n1690
theorem n1691_pure : n1691.noAsk=true := by simp only [n1691,Prim.noAsk,n1_pure,n1690_pure] <;> rfl
def n1692 : Prim := .pair n1080 n1691
theorem n1692_pure : n1692.noAsk=true := by simp only [n1692,Prim.noAsk,n1080_pure,n1691_pure] <;> rfl
def n1693 : Prim := .pair n379 n1692
theorem n1693_pure : n1693.noAsk=true := by simp only [n1693,Prim.noAsk,n379_pure,n1692_pure] <;> rfl
def n1694 : Prim := .comp n1 n1693
theorem n1694_pure : n1694.noAsk=true := by simp only [n1694,Prim.noAsk,n1_pure,n1693_pure] <;> rfl
def n1695 : Prim := .pair n1080 n1694
theorem n1695_pure : n1695.noAsk=true := by simp only [n1695,Prim.noAsk,n1080_pure,n1694_pure] <;> rfl
def n1696 : Prim := .pair n379 n1695
theorem n1696_pure : n1696.noAsk=true := by simp only [n1696,Prim.noAsk,n379_pure,n1695_pure] <;> rfl
def n1697 : Prim := .comp n1 n1696
theorem n1697_pure : n1697.noAsk=true := by simp only [n1697,Prim.noAsk,n1_pure,n1696_pure] <;> rfl
def n1698 : Prim := .pair n1685 n1697
theorem n1698_pure : n1698.noAsk=true := by simp only [n1698,Prim.noAsk,n1685_pure,n1697_pure] <;> rfl
def n1699 : Prim := .pair n110 n1698
theorem n1699_pure : n1699.noAsk=true := by simp only [n1699,Prim.noAsk,n110_pure,n1698_pure] <;> rfl
def n1700 : Prim := .comp n1 n1699
theorem n1700_pure : n1700.noAsk=true := by simp only [n1700,Prim.noAsk,n1_pure,n1699_pure] <;> rfl
def n1701 : Prim := .pair n1065 n1700
theorem n1701_pure : n1701.noAsk=true := by simp only [n1701,Prim.noAsk,n1065_pure,n1700_pure] <;> rfl
def n1702 : Prim := .pair n379 n1701
theorem n1702_pure : n1702.noAsk=true := by simp only [n1702,Prim.noAsk,n379_pure,n1701_pure] <;> rfl
def n1703 : Prim := .comp n1 n1702
theorem n1703_pure : n1703.noAsk=true := by simp only [n1703,Prim.noAsk,n1_pure,n1702_pure] <;> rfl
def n1704 : Prim := .pair n1080 n1703
theorem n1704_pure : n1704.noAsk=true := by simp only [n1704,Prim.noAsk,n1080_pure,n1703_pure] <;> rfl
def n1705 : Prim := .pair n379 n1704
theorem n1705_pure : n1705.noAsk=true := by simp only [n1705,Prim.noAsk,n379_pure,n1704_pure] <;> rfl
def n1706 : Prim := .comp n1 n1705
theorem n1706_pure : n1706.noAsk=true := by simp only [n1706,Prim.noAsk,n1_pure,n1705_pure] <;> rfl
def n1707 : Prim := .pair n1080 n1706
theorem n1707_pure : n1707.noAsk=true := by simp only [n1707,Prim.noAsk,n1080_pure,n1706_pure] <;> rfl
def n1708 : Prim := .pair n379 n1707
theorem n1708_pure : n1708.noAsk=true := by simp only [n1708,Prim.noAsk,n379_pure,n1707_pure] <;> rfl
def n1709 : Prim := .comp n1 n1708
theorem n1709_pure : n1709.noAsk=true := by simp only [n1709,Prim.noAsk,n1_pure,n1708_pure] <;> rfl
def n1710 : Prim := .pair n1637 n1709
theorem n1710_pure : n1710.noAsk=true := by simp only [n1710,Prim.noAsk,n1637_pure,n1709_pure] <;> rfl
def n1711 : Prim := .pair n110 n1710
theorem n1711_pure : n1711.noAsk=true := by simp only [n1711,Prim.noAsk,n110_pure,n1710_pure] <;> rfl
def n1712 : Prim := .comp n1 n1711
theorem n1712_pure : n1712.noAsk=true := by simp only [n1712,Prim.noAsk,n1_pure,n1711_pure] <;> rfl
def n1713 : Prim := .pair n1074 n1712
theorem n1713_pure : n1713.noAsk=true := by simp only [n1713,Prim.noAsk,n1074_pure,n1712_pure] <;> rfl
def n1714 : Prim := .pair n379 n1713
theorem n1714_pure : n1714.noAsk=true := by simp only [n1714,Prim.noAsk,n379_pure,n1713_pure] <;> rfl
def n1715 : Prim := .comp n1 n1714
theorem n1715_pure : n1715.noAsk=true := by simp only [n1715,Prim.noAsk,n1_pure,n1714_pure] <;> rfl
def n1716 : Prim := .pair n1080 n1715
theorem n1716_pure : n1716.noAsk=true := by simp only [n1716,Prim.noAsk,n1080_pure,n1715_pure] <;> rfl
def n1717 : Prim := .pair n379 n1716
theorem n1717_pure : n1717.noAsk=true := by simp only [n1717,Prim.noAsk,n379_pure,n1716_pure] <;> rfl
def n1718 : Prim := .comp n1 n1717
theorem n1718_pure : n1718.noAsk=true := by simp only [n1718,Prim.noAsk,n1_pure,n1717_pure] <;> rfl
def n1719 : Prim := .pair n1631 n1718
theorem n1719_pure : n1719.noAsk=true := by simp only [n1719,Prim.noAsk,n1631_pure,n1718_pure] <;> rfl
def n1720 : Prim := .pair n110 n1719
theorem n1720_pure : n1720.noAsk=true := by simp only [n1720,Prim.noAsk,n110_pure,n1719_pure] <;> rfl
def n1721 : Prim := .comp n1 n1720
theorem n1721_pure : n1721.noAsk=true := by simp only [n1721,Prim.noAsk,n1_pure,n1720_pure] <;> rfl
def n1722 : Prim := .pair n1074 n1721
theorem n1722_pure : n1722.noAsk=true := by simp only [n1722,Prim.noAsk,n1074_pure,n1721_pure] <;> rfl
def n1723 : Prim := .pair n379 n1722
theorem n1723_pure : n1723.noAsk=true := by simp only [n1723,Prim.noAsk,n379_pure,n1722_pure] <;> rfl
def n1724 : Prim := .comp n1 n1723
theorem n1724_pure : n1724.noAsk=true := by simp only [n1724,Prim.noAsk,n1_pure,n1723_pure] <;> rfl
def n1725 : Prim := .pair n1628 n1724
theorem n1725_pure : n1725.noAsk=true := by simp only [n1725,Prim.noAsk,n1628_pure,n1724_pure] <;> rfl
def n1726 : Prim := .pair n110 n1725
theorem n1726_pure : n1726.noAsk=true := by simp only [n1726,Prim.noAsk,n110_pure,n1725_pure] <;> rfl
def n1727 : Prim := .comp n1 n1726
theorem n1727_pure : n1727.noAsk=true := by simp only [n1727,Prim.noAsk,n1_pure,n1726_pure] <;> rfl
def n1728 : Prim := .pair n1727 n1045
theorem n1728_pure : n1728.noAsk=true := by simp only [n1728,Prim.noAsk,n1727_pure,n1045_pure] <;> rfl
def n1729 : Prim := .pair n379 n1728
theorem n1729_pure : n1729.noAsk=true := by simp only [n1729,Prim.noAsk,n379_pure,n1728_pure] <;> rfl
def n1730 : Prim := .comp n1 n1729
theorem n1730_pure : n1730.noAsk=true := by simp only [n1730,Prim.noAsk,n1_pure,n1729_pure] <;> rfl
def n1731 : Prim := .pair n1038 n1730
theorem n1731_pure : n1731.noAsk=true := by simp only [n1731,Prim.noAsk,n1038_pure,n1730_pure] <;> rfl
def n1732 : Prim := .pair n114 n1731
theorem n1732_pure : n1732.noAsk=true := by simp only [n1732,Prim.noAsk,n114_pure,n1731_pure] <;> rfl
def n1733 : Prim := .comp n1 n1732
theorem n1733_pure : n1733.noAsk=true := by simp only [n1733,Prim.noAsk,n1_pure,n1732_pure] <;> rfl
def n1734 : Prim := .pair n1080 n1191
theorem n1734_pure : n1734.noAsk=true := by simp only [n1734,Prim.noAsk,n1080_pure,n1191_pure] <;> rfl
def n1735 : Prim := .pair n379 n1734
theorem n1735_pure : n1735.noAsk=true := by simp only [n1735,Prim.noAsk,n379_pure,n1734_pure] <;> rfl
def n1736 : Prim := .comp n1 n1735
theorem n1736_pure : n1736.noAsk=true := by simp only [n1736,Prim.noAsk,n1_pure,n1735_pure] <;> rfl
def n1737 : Prim := .pair n1080 n1736
theorem n1737_pure : n1737.noAsk=true := by simp only [n1737,Prim.noAsk,n1080_pure,n1736_pure] <;> rfl
def n1738 : Prim := .pair n379 n1737
theorem n1738_pure : n1738.noAsk=true := by simp only [n1738,Prim.noAsk,n379_pure,n1737_pure] <;> rfl
def n1739 : Prim := .comp n1 n1738
theorem n1739_pure : n1739.noAsk=true := by simp only [n1739,Prim.noAsk,n1_pure,n1738_pure] <;> rfl
def n1740 : Prim := .pair n1631 n1739
theorem n1740_pure : n1740.noAsk=true := by simp only [n1740,Prim.noAsk,n1631_pure,n1739_pure] <;> rfl
def n1741 : Prim := .pair n110 n1740
theorem n1741_pure : n1741.noAsk=true := by simp only [n1741,Prim.noAsk,n110_pure,n1740_pure] <;> rfl
def n1742 : Prim := .comp n1 n1741
theorem n1742_pure : n1742.noAsk=true := by simp only [n1742,Prim.noAsk,n1_pure,n1741_pure] <;> rfl
def n1743 : Prim := .pair n1074 n1742
theorem n1743_pure : n1743.noAsk=true := by simp only [n1743,Prim.noAsk,n1074_pure,n1742_pure] <;> rfl
def n1744 : Prim := .pair n379 n1743
theorem n1744_pure : n1744.noAsk=true := by simp only [n1744,Prim.noAsk,n379_pure,n1743_pure] <;> rfl
def n1745 : Prim := .comp n1 n1744
theorem n1745_pure : n1745.noAsk=true := by simp only [n1745,Prim.noAsk,n1_pure,n1744_pure] <;> rfl
def n1746 : Prim := .pair n1080 n1745
theorem n1746_pure : n1746.noAsk=true := by simp only [n1746,Prim.noAsk,n1080_pure,n1745_pure] <;> rfl
def n1747 : Prim := .pair n379 n1746
theorem n1747_pure : n1747.noAsk=true := by simp only [n1747,Prim.noAsk,n379_pure,n1746_pure] <;> rfl
def n1748 : Prim := .comp n1 n1747
theorem n1748_pure : n1748.noAsk=true := by simp only [n1748,Prim.noAsk,n1_pure,n1747_pure] <;> rfl
def n1749 : Prim := .pair n1050 n1748
theorem n1749_pure : n1749.noAsk=true := by simp only [n1749,Prim.noAsk,n1050_pure,n1748_pure] <;> rfl
def n1750 : Prim := .pair n110 n1749
theorem n1750_pure : n1750.noAsk=true := by simp only [n1750,Prim.noAsk,n110_pure,n1749_pure] <;> rfl
def n1751 : Prim := .comp n1 n1750
theorem n1751_pure : n1751.noAsk=true := by simp only [n1751,Prim.noAsk,n1_pure,n1750_pure] <;> rfl
def n1752 : Prim := .pair n1733 n1751
theorem n1752_pure : n1752.noAsk=true := by simp only [n1752,Prim.noAsk,n1733_pure,n1751_pure] <;> rfl
def n1753 : Prim := .pair n379 n1752
theorem n1753_pure : n1753.noAsk=true := by simp only [n1753,Prim.noAsk,n379_pure,n1752_pure] <;> rfl
def n1754 : Prim := .comp n1 n1753
theorem n1754_pure : n1754.noAsk=true := by simp only [n1754,Prim.noAsk,n1_pure,n1753_pure] <;> rfl
def n1755 : Prim := .pair n1047 n1045
theorem n1755_pure : n1755.noAsk=true := by simp only [n1755,Prim.noAsk,n1047_pure,n1045_pure] <;> rfl
def n1756 : Prim := .pair n379 n1755
theorem n1756_pure : n1756.noAsk=true := by simp only [n1756,Prim.noAsk,n379_pure,n1755_pure] <;> rfl
def n1757 : Prim := .comp n1 n1756
theorem n1757_pure : n1757.noAsk=true := by simp only [n1757,Prim.noAsk,n1_pure,n1756_pure] <;> rfl
def n1758 : Prim := .pair n1038 n1757
theorem n1758_pure : n1758.noAsk=true := by simp only [n1758,Prim.noAsk,n1038_pure,n1757_pure] <;> rfl
def n1759 : Prim := .pair n114 n1758
theorem n1759_pure : n1759.noAsk=true := by simp only [n1759,Prim.noAsk,n114_pure,n1758_pure] <;> rfl
def n1760 : Prim := .comp n1 n1759
theorem n1760_pure : n1760.noAsk=true := by simp only [n1760,Prim.noAsk,n1_pure,n1759_pure] <;> rfl
def n1761 : Prim := .pair n1056 n1745
theorem n1761_pure : n1761.noAsk=true := by simp only [n1761,Prim.noAsk,n1056_pure,n1745_pure] <;> rfl
def n1762 : Prim := .pair n379 n1761
theorem n1762_pure : n1762.noAsk=true := by simp only [n1762,Prim.noAsk,n379_pure,n1761_pure] <;> rfl
def n1763 : Prim := .comp n1 n1762
theorem n1763_pure : n1763.noAsk=true := by simp only [n1763,Prim.noAsk,n1_pure,n1762_pure] <;> rfl
def n1764 : Prim := .pair n1080 n1763
theorem n1764_pure : n1764.noAsk=true := by simp only [n1764,Prim.noAsk,n1080_pure,n1763_pure] <;> rfl
def n1765 : Prim := .pair n379 n1764
theorem n1765_pure : n1765.noAsk=true := by simp only [n1765,Prim.noAsk,n379_pure,n1764_pure] <;> rfl
def n1766 : Prim := .comp n1 n1765
theorem n1766_pure : n1766.noAsk=true := by simp only [n1766,Prim.noAsk,n1_pure,n1765_pure] <;> rfl
def n1767 : Prim := .pair n1050 n1766
theorem n1767_pure : n1767.noAsk=true := by simp only [n1767,Prim.noAsk,n1050_pure,n1766_pure] <;> rfl
def n1768 : Prim := .pair n110 n1767
theorem n1768_pure : n1768.noAsk=true := by simp only [n1768,Prim.noAsk,n110_pure,n1767_pure] <;> rfl
def n1769 : Prim := .comp n1 n1768
theorem n1769_pure : n1769.noAsk=true := by simp only [n1769,Prim.noAsk,n1_pure,n1768_pure] <;> rfl
def n1770 : Prim := .pair n1760 n1769
theorem n1770_pure : n1770.noAsk=true := by simp only [n1770,Prim.noAsk,n1760_pure,n1769_pure] <;> rfl
def n1771 : Prim := .pair n379 n1770
theorem n1771_pure : n1771.noAsk=true := by simp only [n1771,Prim.noAsk,n379_pure,n1770_pure] <;> rfl
def n1772 : Prim := .comp n1 n1771
theorem n1772_pure : n1772.noAsk=true := by simp only [n1772,Prim.noAsk,n1_pure,n1771_pure] <;> rfl
def n1773 : Prim := .pair n1754 n1772
theorem n1773_pure : n1773.noAsk=true := by simp only [n1773,Prim.noAsk,n1754_pure,n1772_pure] <;> rfl
def n1774 : Prim := .pair n110 n1773
theorem n1774_pure : n1774.noAsk=true := by simp only [n1774,Prim.noAsk,n110_pure,n1773_pure] <;> rfl
def n1775 : Prim := .comp n1 n1774
theorem n1775_pure : n1775.noAsk=true := by simp only [n1775,Prim.noAsk,n1_pure,n1774_pure] <;> rfl
def n1776 : Prim := .pair n1065 n1775
theorem n1776_pure : n1776.noAsk=true := by simp only [n1776,Prim.noAsk,n1065_pure,n1775_pure] <;> rfl
def n1777 : Prim := .pair n379 n1776
theorem n1777_pure : n1777.noAsk=true := by simp only [n1777,Prim.noAsk,n379_pure,n1776_pure] <;> rfl
def n1778 : Prim := .comp n1 n1777
theorem n1778_pure : n1778.noAsk=true := by simp only [n1778,Prim.noAsk,n1_pure,n1777_pure] <;> rfl
def n1779 : Prim := .pair n1778 n1068
theorem n1779_pure : n1779.noAsk=true := by simp only [n1779,Prim.noAsk,n1778_pure,n1068_pure] <;> rfl
def n1780 : Prim := .pair n379 n1779
theorem n1780_pure : n1780.noAsk=true := by simp only [n1780,Prim.noAsk,n379_pure,n1779_pure] <;> rfl
def n1781 : Prim := .comp n1 n1780
theorem n1781_pure : n1781.noAsk=true := by simp only [n1781,Prim.noAsk,n1_pure,n1780_pure] <;> rfl
def n1782 : Prim := .pair n1451 n1781
theorem n1782_pure : n1782.noAsk=true := by simp only [n1782,Prim.noAsk,n1451_pure,n1781_pure] <;> rfl
def n1783 : Prim := .pair n114 n1782
theorem n1783_pure : n1783.noAsk=true := by simp only [n1783,Prim.noAsk,n114_pure,n1782_pure] <;> rfl
def n1784 : Prim := .comp n1 n1783
theorem n1784_pure : n1784.noAsk=true := by simp only [n1784,Prim.noAsk,n1_pure,n1783_pure] <;> rfl
def n1785 : Prim := .pair n1034 n1050
theorem n1785_pure : n1785.noAsk=true := by simp only [n1785,Prim.noAsk,n1034_pure,n1050_pure] <;> rfl
def n1786 : Prim := .pair n379 n1785
theorem n1786_pure : n1786.noAsk=true := by simp only [n1786,Prim.noAsk,n379_pure,n1785_pure] <;> rfl
def n1787 : Prim := .comp n1 n1786
theorem n1787_pure : n1787.noAsk=true := by simp only [n1787,Prim.noAsk,n1_pure,n1786_pure] <;> rfl
def n1788 : Prim := .pair n1050 n1787
theorem n1788_pure : n1788.noAsk=true := by simp only [n1788,Prim.noAsk,n1050_pure,n1787_pure] <;> rfl
def n1789 : Prim := .pair n110 n1788
theorem n1789_pure : n1789.noAsk=true := by simp only [n1789,Prim.noAsk,n110_pure,n1788_pure] <;> rfl
def n1790 : Prim := .comp n1 n1789
theorem n1790_pure : n1790.noAsk=true := by simp only [n1790,Prim.noAsk,n1_pure,n1789_pure] <;> rfl
def n1791 : Prim := .pair n1784 n1790
theorem n1791_pure : n1791.noAsk=true := by simp only [n1791,Prim.noAsk,n1784_pure,n1790_pure] <;> rfl
def n1792 : Prim := .pair n379 n1791
theorem n1792_pure : n1792.noAsk=true := by simp only [n1792,Prim.noAsk,n379_pure,n1791_pure] <;> rfl
def n1793 : Prim := .comp n1 n1792
theorem n1793_pure : n1793.noAsk=true := by simp only [n1793,Prim.noAsk,n1_pure,n1792_pure] <;> rfl
def n1794 : Prim := .pair n1047 n1793
theorem n1794_pure : n1794.noAsk=true := by simp only [n1794,Prim.noAsk,n1047_pure,n1793_pure] <;> rfl
def n1795 : Prim := .pair n379 n1794
theorem n1795_pure : n1795.noAsk=true := by simp only [n1795,Prim.noAsk,n379_pure,n1794_pure] <;> rfl
def n1796 : Prim := .comp n1 n1795
theorem n1796_pure : n1796.noAsk=true := by simp only [n1796,Prim.noAsk,n1_pure,n1795_pure] <;> rfl
def n1797 : Prim := .pair n1080 n1796
theorem n1797_pure : n1797.noAsk=true := by simp only [n1797,Prim.noAsk,n1080_pure,n1796_pure] <;> rfl
def n1798 : Prim := .pair n379 n1797
theorem n1798_pure : n1798.noAsk=true := by simp only [n1798,Prim.noAsk,n379_pure,n1797_pure] <;> rfl
def n1799 : Prim := .comp n1 n1798
theorem n1799_pure : n1799.noAsk=true := by simp only [n1799,Prim.noAsk,n1_pure,n1798_pure] <;> rfl
def n1800 : Prim := .pair n1045 n1793
theorem n1800_pure : n1800.noAsk=true := by simp only [n1800,Prim.noAsk,n1045_pure,n1793_pure] <;> rfl
def n1801 : Prim := .pair n379 n1800
theorem n1801_pure : n1801.noAsk=true := by simp only [n1801,Prim.noAsk,n379_pure,n1800_pure] <;> rfl
def n1802 : Prim := .comp n1 n1801
theorem n1802_pure : n1802.noAsk=true := by simp only [n1802,Prim.noAsk,n1_pure,n1801_pure] <;> rfl
def n1803 : Prim := .pair n1056 n1802
theorem n1803_pure : n1803.noAsk=true := by simp only [n1803,Prim.noAsk,n1056_pure,n1802_pure] <;> rfl
def n1804 : Prim := .pair n379 n1803
theorem n1804_pure : n1804.noAsk=true := by simp only [n1804,Prim.noAsk,n379_pure,n1803_pure] <;> rfl
def n1805 : Prim := .comp n1 n1804
theorem n1805_pure : n1805.noAsk=true := by simp only [n1805,Prim.noAsk,n1_pure,n1804_pure] <;> rfl
def n1806 : Prim := .pair n1080 n1805
theorem n1806_pure : n1806.noAsk=true := by simp only [n1806,Prim.noAsk,n1080_pure,n1805_pure] <;> rfl
def n1807 : Prim := .pair n379 n1806
theorem n1807_pure : n1807.noAsk=true := by simp only [n1807,Prim.noAsk,n379_pure,n1806_pure] <;> rfl
def n1808 : Prim := .comp n1 n1807
theorem n1808_pure : n1808.noAsk=true := by simp only [n1808,Prim.noAsk,n1_pure,n1807_pure] <;> rfl
def n1809 : Prim := .pair n1799 n1808
theorem n1809_pure : n1809.noAsk=true := by simp only [n1809,Prim.noAsk,n1799_pure,n1808_pure] <;> rfl
def n1810 : Prim := .pair n110 n1809
theorem n1810_pure : n1810.noAsk=true := by simp only [n1810,Prim.noAsk,n110_pure,n1809_pure] <;> rfl
def n1811 : Prim := .comp n1 n1810
theorem n1811_pure : n1811.noAsk=true := by simp only [n1811,Prim.noAsk,n1_pure,n1810_pure] <;> rfl
def n1812 : Prim := .pair n1074 n1811
theorem n1812_pure : n1812.noAsk=true := by simp only [n1812,Prim.noAsk,n1074_pure,n1811_pure] <;> rfl
def n1813 : Prim := .pair n379 n1812
theorem n1813_pure : n1813.noAsk=true := by simp only [n1813,Prim.noAsk,n379_pure,n1812_pure] <;> rfl
def n1814 : Prim := .comp n1 n1813
theorem n1814_pure : n1814.noAsk=true := by simp only [n1814,Prim.noAsk,n1_pure,n1813_pure] <;> rfl
def n1815 : Prim := .pair n1814 n1148
theorem n1815_pure : n1815.noAsk=true := by simp only [n1815,Prim.noAsk,n1814_pure,n1148_pure] <;> rfl
def n1816 : Prim := .pair n379 n1815
theorem n1816_pure : n1816.noAsk=true := by simp only [n1816,Prim.noAsk,n379_pure,n1815_pure] <;> rfl
def n1817 : Prim := .comp n1 n1816
theorem n1817_pure : n1817.noAsk=true := by simp only [n1817,Prim.noAsk,n1_pure,n1816_pure] <;> rfl
def n1818 : Prim := .pair n1080 n1817
theorem n1818_pure : n1818.noAsk=true := by simp only [n1818,Prim.noAsk,n1080_pure,n1817_pure] <;> rfl
def n1819 : Prim := .pair n379 n1818
theorem n1819_pure : n1819.noAsk=true := by simp only [n1819,Prim.noAsk,n379_pure,n1818_pure] <;> rfl
def n1820 : Prim := .comp n1 n1819
theorem n1820_pure : n1820.noAsk=true := by simp only [n1820,Prim.noAsk,n1_pure,n1819_pure] <;> rfl
def n1821 : Prim := .pair n1050 n1820
theorem n1821_pure : n1821.noAsk=true := by simp only [n1821,Prim.noAsk,n1050_pure,n1820_pure] <;> rfl
def n1822 : Prim := .pair n110 n1821
theorem n1822_pure : n1822.noAsk=true := by simp only [n1822,Prim.noAsk,n110_pure,n1821_pure] <;> rfl
def n1823 : Prim := .comp n1 n1822
theorem n1823_pure : n1823.noAsk=true := by simp only [n1823,Prim.noAsk,n1_pure,n1822_pure] <;> rfl
def n1824 : Prim := .pair n1442 n1823
theorem n1824_pure : n1824.noAsk=true := by simp only [n1824,Prim.noAsk,n1442_pure,n1823_pure] <;> rfl
def n1825 : Prim := .pair n379 n1824
theorem n1825_pure : n1825.noAsk=true := by simp only [n1825,Prim.noAsk,n379_pure,n1824_pure] <;> rfl
def n1826 : Prim := .comp n1 n1825
theorem n1826_pure : n1826.noAsk=true := by simp only [n1826,Prim.noAsk,n1_pure,n1825_pure] <;> rfl
def n1827 : Prim := .pair n1041 n1041
theorem n1827_pure : n1827.noAsk=true := by simp only [n1827,Prim.noAsk,n1041_pure,n1041_pure] <;> rfl
def n1828 : Prim := .pair n110 n1827
theorem n1828_pure : n1828.noAsk=true := by simp only [n1828,Prim.noAsk,n110_pure,n1827_pure] <;> rfl
def n1829 : Prim := .comp n1 n1828
theorem n1829_pure : n1829.noAsk=true := by simp only [n1829,Prim.noAsk,n1_pure,n1828_pure] <;> rfl
def n1830 : Prim := .pair n1038 n1107
theorem n1830_pure : n1830.noAsk=true := by simp only [n1830,Prim.noAsk,n1038_pure,n1107_pure] <;> rfl
def n1831 : Prim := .pair n110 n1830
theorem n1831_pure : n1831.noAsk=true := by simp only [n1831,Prim.noAsk,n110_pure,n1830_pure] <;> rfl
def n1832 : Prim := .comp n1 n1831
theorem n1832_pure : n1832.noAsk=true := by simp only [n1832,Prim.noAsk,n1_pure,n1831_pure] <;> rfl
def n1833 : Prim := .pair n1829 n1832
theorem n1833_pure : n1833.noAsk=true := by simp only [n1833,Prim.noAsk,n1829_pure,n1832_pure] <;> rfl
def n1834 : Prim := .pair n110 n1833
theorem n1834_pure : n1834.noAsk=true := by simp only [n1834,Prim.noAsk,n110_pure,n1833_pure] <;> rfl
def n1835 : Prim := .comp n1 n1834
theorem n1835_pure : n1835.noAsk=true := by simp only [n1835,Prim.noAsk,n1_pure,n1834_pure] <;> rfl
def n1836 : Prim := .pair n1835 n1045
theorem n1836_pure : n1836.noAsk=true := by simp only [n1836,Prim.noAsk,n1835_pure,n1045_pure] <;> rfl
def n1837 : Prim := .pair n379 n1836
theorem n1837_pure : n1837.noAsk=true := by simp only [n1837,Prim.noAsk,n379_pure,n1836_pure] <;> rfl
def n1838 : Prim := .comp n1 n1837
theorem n1838_pure : n1838.noAsk=true := by simp only [n1838,Prim.noAsk,n1_pure,n1837_pure] <;> rfl
def n1839 : Prim := .pair n1038 n1838
theorem n1839_pure : n1839.noAsk=true := by simp only [n1839,Prim.noAsk,n1038_pure,n1838_pure] <;> rfl
def n1840 : Prim := .pair n114 n1839
theorem n1840_pure : n1840.noAsk=true := by simp only [n1840,Prim.noAsk,n114_pure,n1839_pure] <;> rfl
def n1841 : Prim := .comp n1 n1840
theorem n1841_pure : n1841.noAsk=true := by simp only [n1841,Prim.noAsk,n1_pure,n1840_pure] <;> rfl
def n1842 : Prim := .pair n1056 n1817
theorem n1842_pure : n1842.noAsk=true := by simp only [n1842,Prim.noAsk,n1056_pure,n1817_pure] <;> rfl
def n1843 : Prim := .pair n379 n1842
theorem n1843_pure : n1843.noAsk=true := by simp only [n1843,Prim.noAsk,n379_pure,n1842_pure] <;> rfl
def n1844 : Prim := .comp n1 n1843
theorem n1844_pure : n1844.noAsk=true := by simp only [n1844,Prim.noAsk,n1_pure,n1843_pure] <;> rfl
def n1845 : Prim := .pair n1080 n1844
theorem n1845_pure : n1845.noAsk=true := by simp only [n1845,Prim.noAsk,n1080_pure,n1844_pure] <;> rfl
def n1846 : Prim := .pair n379 n1845
theorem n1846_pure : n1846.noAsk=true := by simp only [n1846,Prim.noAsk,n379_pure,n1845_pure] <;> rfl
def n1847 : Prim := .comp n1 n1846
theorem n1847_pure : n1847.noAsk=true := by simp only [n1847,Prim.noAsk,n1_pure,n1846_pure] <;> rfl
def n1848 : Prim := .pair n1050 n1847
theorem n1848_pure : n1848.noAsk=true := by simp only [n1848,Prim.noAsk,n1050_pure,n1847_pure] <;> rfl
def n1849 : Prim := .pair n110 n1848
theorem n1849_pure : n1849.noAsk=true := by simp only [n1849,Prim.noAsk,n110_pure,n1848_pure] <;> rfl
def n1850 : Prim := .comp n1 n1849
theorem n1850_pure : n1850.noAsk=true := by simp only [n1850,Prim.noAsk,n1_pure,n1849_pure] <;> rfl
def n1851 : Prim := .pair n1841 n1850
theorem n1851_pure : n1851.noAsk=true := by simp only [n1851,Prim.noAsk,n1841_pure,n1850_pure] <;> rfl
def n1852 : Prim := .pair n379 n1851
theorem n1852_pure : n1852.noAsk=true := by simp only [n1852,Prim.noAsk,n379_pure,n1851_pure] <;> rfl
def n1853 : Prim := .comp n1 n1852
theorem n1853_pure : n1853.noAsk=true := by simp only [n1853,Prim.noAsk,n1_pure,n1852_pure] <;> rfl
def n1854 : Prim := .pair n1826 n1853
theorem n1854_pure : n1854.noAsk=true := by simp only [n1854,Prim.noAsk,n1826_pure,n1853_pure] <;> rfl
def n1855 : Prim := .pair n110 n1854
theorem n1855_pure : n1855.noAsk=true := by simp only [n1855,Prim.noAsk,n110_pure,n1854_pure] <;> rfl
def n1856 : Prim := .comp n1 n1855
theorem n1856_pure : n1856.noAsk=true := by simp only [n1856,Prim.noAsk,n1_pure,n1855_pure] <;> rfl
def n1857 : Prim := .pair n1065 n1856
theorem n1857_pure : n1857.noAsk=true := by simp only [n1857,Prim.noAsk,n1065_pure,n1856_pure] <;> rfl
def n1858 : Prim := .pair n379 n1857
theorem n1858_pure : n1858.noAsk=true := by simp only [n1858,Prim.noAsk,n379_pure,n1857_pure] <;> rfl
def n1859 : Prim := .comp n1 n1858
theorem n1859_pure : n1859.noAsk=true := by simp only [n1859,Prim.noAsk,n1_pure,n1858_pure] <;> rfl
def n1860 : Prim := .pair n1047 n1086
theorem n1860_pure : n1860.noAsk=true := by simp only [n1860,Prim.noAsk,n1047_pure,n1086_pure] <;> rfl
def n1861 : Prim := .pair n379 n1860
theorem n1861_pure : n1861.noAsk=true := by simp only [n1861,Prim.noAsk,n379_pure,n1860_pure] <;> rfl
def n1862 : Prim := .comp n1 n1861
theorem n1862_pure : n1862.noAsk=true := by simp only [n1862,Prim.noAsk,n1_pure,n1861_pure] <;> rfl
def n1863 : Prim := .pair n1862 n1047
theorem n1863_pure : n1863.noAsk=true := by simp only [n1863,Prim.noAsk,n1862_pure,n1047_pure] <;> rfl
def n1864 : Prim := .pair n379 n1863
theorem n1864_pure : n1864.noAsk=true := by simp only [n1864,Prim.noAsk,n379_pure,n1863_pure] <;> rfl
def n1865 : Prim := .comp n1 n1864
theorem n1865_pure : n1865.noAsk=true := by simp only [n1865,Prim.noAsk,n1_pure,n1864_pure] <;> rfl
def n1866 : Prim := .pair n1038 n1865
theorem n1866_pure : n1866.noAsk=true := by simp only [n1866,Prim.noAsk,n1038_pure,n1865_pure] <;> rfl
def n1867 : Prim := .pair n110 n1866
theorem n1867_pure : n1867.noAsk=true := by simp only [n1867,Prim.noAsk,n110_pure,n1866_pure] <;> rfl
def n1868 : Prim := .comp n1 n1867
theorem n1868_pure : n1868.noAsk=true := by simp only [n1868,Prim.noAsk,n1_pure,n1867_pure] <;> rfl
def n1869 : Prim := .pair n1038 n1868
theorem n1869_pure : n1869.noAsk=true := by simp only [n1869,Prim.noAsk,n1038_pure,n1868_pure] <;> rfl
def n1870 : Prim := .pair n110 n1869
theorem n1870_pure : n1870.noAsk=true := by simp only [n1870,Prim.noAsk,n110_pure,n1869_pure] <;> rfl
def n1871 : Prim := .comp n1 n1870
theorem n1871_pure : n1871.noAsk=true := by simp only [n1871,Prim.noAsk,n1_pure,n1870_pure] <;> rfl
def n1872 : Prim := .pair n1041 n1871
theorem n1872_pure : n1872.noAsk=true := by simp only [n1872,Prim.noAsk,n1041_pure,n1871_pure] <;> rfl
def n1873 : Prim := .pair n110 n1872
theorem n1873_pure : n1873.noAsk=true := by simp only [n1873,Prim.noAsk,n110_pure,n1872_pure] <;> rfl
def n1874 : Prim := .comp n1 n1873
theorem n1874_pure : n1874.noAsk=true := by simp only [n1874,Prim.noAsk,n1_pure,n1873_pure] <;> rfl
def n1875 : Prim := .pair n1874 n1045
theorem n1875_pure : n1875.noAsk=true := by simp only [n1875,Prim.noAsk,n1874_pure,n1045_pure] <;> rfl
def n1876 : Prim := .pair n379 n1875
theorem n1876_pure : n1876.noAsk=true := by simp only [n1876,Prim.noAsk,n379_pure,n1875_pure] <;> rfl
def n1877 : Prim := .comp n1 n1876
theorem n1877_pure : n1877.noAsk=true := by simp only [n1877,Prim.noAsk,n1_pure,n1876_pure] <;> rfl
def n1878 : Prim := .pair n1038 n1877
theorem n1878_pure : n1878.noAsk=true := by simp only [n1878,Prim.noAsk,n1038_pure,n1877_pure] <;> rfl
def n1879 : Prim := .pair n114 n1878
theorem n1879_pure : n1879.noAsk=true := by simp only [n1879,Prim.noAsk,n114_pure,n1878_pure] <;> rfl
def n1880 : Prim := .comp n1 n1879
theorem n1880_pure : n1880.noAsk=true := by simp only [n1880,Prim.noAsk,n1_pure,n1879_pure] <;> rfl
def n1881 : Prim := .pair n1197 n1151
theorem n1881_pure : n1881.noAsk=true := by simp only [n1881,Prim.noAsk,n1197_pure,n1151_pure] <;> rfl
def n1882 : Prim := .pair n379 n1881
theorem n1882_pure : n1882.noAsk=true := by simp only [n1882,Prim.noAsk,n379_pure,n1881_pure] <;> rfl
def n1883 : Prim := .comp n1 n1882
theorem n1883_pure : n1883.noAsk=true := by simp only [n1883,Prim.noAsk,n1_pure,n1882_pure] <;> rfl
def n1884 : Prim := .pair n1045 n1883
theorem n1884_pure : n1884.noAsk=true := by simp only [n1884,Prim.noAsk,n1045_pure,n1883_pure] <;> rfl
def n1885 : Prim := .pair n379 n1884
theorem n1885_pure : n1885.noAsk=true := by simp only [n1885,Prim.noAsk,n379_pure,n1884_pure] <;> rfl
def n1886 : Prim := .comp n1 n1885
theorem n1886_pure : n1886.noAsk=true := by simp only [n1886,Prim.noAsk,n1_pure,n1885_pure] <;> rfl
def n1887 : Prim := .pair n1886 n1038
theorem n1887_pure : n1887.noAsk=true := by simp only [n1887,Prim.noAsk,n1886_pure,n1038_pure] <;> rfl
def n1888 : Prim := .pair n110 n1887
theorem n1888_pure : n1888.noAsk=true := by simp only [n1888,Prim.noAsk,n110_pure,n1887_pure] <;> rfl
def n1889 : Prim := .comp n1 n1888
theorem n1889_pure : n1889.noAsk=true := by simp only [n1889,Prim.noAsk,n1_pure,n1888_pure] <;> rfl
def n1890 : Prim := .pair n1368 n1889
theorem n1890_pure : n1890.noAsk=true := by simp only [n1890,Prim.noAsk,n1368_pure,n1889_pure] <;> rfl
def n1891 : Prim := .pair n379 n1890
theorem n1891_pure : n1891.noAsk=true := by simp only [n1891,Prim.noAsk,n379_pure,n1890_pure] <;> rfl
def n1892 : Prim := .comp n1 n1891
theorem n1892_pure : n1892.noAsk=true := by simp only [n1892,Prim.noAsk,n1_pure,n1891_pure] <;> rfl
def n1893 : Prim := .pair n1038 n1886
theorem n1893_pure : n1893.noAsk=true := by simp only [n1893,Prim.noAsk,n1038_pure,n1886_pure] <;> rfl
def n1894 : Prim := .pair n110 n1893
theorem n1894_pure : n1894.noAsk=true := by simp only [n1894,Prim.noAsk,n110_pure,n1893_pure] <;> rfl
def n1895 : Prim := .comp n1 n1894
theorem n1895_pure : n1895.noAsk=true := by simp only [n1895,Prim.noAsk,n1_pure,n1894_pure] <;> rfl
def n1896 : Prim := .pair n1368 n1895
theorem n1896_pure : n1896.noAsk=true := by simp only [n1896,Prim.noAsk,n1368_pure,n1895_pure] <;> rfl
def n1897 : Prim := .pair n379 n1896
theorem n1897_pure : n1897.noAsk=true := by simp only [n1897,Prim.noAsk,n379_pure,n1896_pure] <;> rfl
def n1898 : Prim := .comp n1 n1897
theorem n1898_pure : n1898.noAsk=true := by simp only [n1898,Prim.noAsk,n1_pure,n1897_pure] <;> rfl
def n1899 : Prim := .pair n1892 n1898
theorem n1899_pure : n1899.noAsk=true := by simp only [n1899,Prim.noAsk,n1892_pure,n1898_pure] <;> rfl
def n1900 : Prim := .pair n110 n1899
theorem n1900_pure : n1900.noAsk=true := by simp only [n1900,Prim.noAsk,n110_pure,n1899_pure] <;> rfl
def n1901 : Prim := .comp n1 n1900
theorem n1901_pure : n1901.noAsk=true := by simp only [n1901,Prim.noAsk,n1_pure,n1900_pure] <;> rfl
def n1902 : Prim := .pair n1065 n1901
theorem n1902_pure : n1902.noAsk=true := by simp only [n1902,Prim.noAsk,n1065_pure,n1901_pure] <;> rfl
def n1903 : Prim := .pair n379 n1902
theorem n1903_pure : n1903.noAsk=true := by simp only [n1903,Prim.noAsk,n379_pure,n1902_pure] <;> rfl
def n1904 : Prim := .comp n1 n1903
theorem n1904_pure : n1904.noAsk=true := by simp only [n1904,Prim.noAsk,n1_pure,n1903_pure] <;> rfl
def n1905 : Prim := .pair n1056 n1904
theorem n1905_pure : n1905.noAsk=true := by simp only [n1905,Prim.noAsk,n1056_pure,n1904_pure] <;> rfl
def n1906 : Prim := .pair n379 n1905
theorem n1906_pure : n1906.noAsk=true := by simp only [n1906,Prim.noAsk,n379_pure,n1905_pure] <;> rfl
def n1907 : Prim := .comp n1 n1906
theorem n1907_pure : n1907.noAsk=true := by simp only [n1907,Prim.noAsk,n1_pure,n1906_pure] <;> rfl
def n1908 : Prim := .pair n1080 n1907
theorem n1908_pure : n1908.noAsk=true := by simp only [n1908,Prim.noAsk,n1080_pure,n1907_pure] <;> rfl
def n1909 : Prim := .pair n379 n1908
theorem n1909_pure : n1909.noAsk=true := by simp only [n1909,Prim.noAsk,n379_pure,n1908_pure] <;> rfl
def n1910 : Prim := .comp n1 n1909
theorem n1910_pure : n1910.noAsk=true := by simp only [n1910,Prim.noAsk,n1_pure,n1909_pure] <;> rfl
def n1911 : Prim := .pair n1050 n1910
theorem n1911_pure : n1911.noAsk=true := by simp only [n1911,Prim.noAsk,n1050_pure,n1910_pure] <;> rfl
def n1912 : Prim := .pair n110 n1911
theorem n1912_pure : n1912.noAsk=true := by simp only [n1912,Prim.noAsk,n110_pure,n1911_pure] <;> rfl
def n1913 : Prim := .comp n1 n1912
theorem n1913_pure : n1913.noAsk=true := by simp only [n1913,Prim.noAsk,n1_pure,n1912_pure] <;> rfl
def n1914 : Prim := .pair n1880 n1913
theorem n1914_pure : n1914.noAsk=true := by simp only [n1914,Prim.noAsk,n1880_pure,n1913_pure] <;> rfl
def n1915 : Prim := .pair n379 n1914
theorem n1915_pure : n1915.noAsk=true := by simp only [n1915,Prim.noAsk,n379_pure,n1914_pure] <;> rfl
def n1916 : Prim := .comp n1 n1915
theorem n1916_pure : n1916.noAsk=true := by simp only [n1916,Prim.noAsk,n1_pure,n1915_pure] <;> rfl
def n1917 : Prim := .pair n1427 n1047
theorem n1917_pure : n1917.noAsk=true := by simp only [n1917,Prim.noAsk,n1427_pure,n1047_pure] <;> rfl
def n1918 : Prim := .pair n379 n1917
theorem n1918_pure : n1918.noAsk=true := by simp only [n1918,Prim.noAsk,n379_pure,n1917_pure] <;> rfl
def n1919 : Prim := .comp n1 n1918
theorem n1919_pure : n1919.noAsk=true := by simp only [n1919,Prim.noAsk,n1_pure,n1918_pure] <;> rfl
def n1920 : Prim := .pair n1034 n1919
theorem n1920_pure : n1920.noAsk=true := by simp only [n1920,Prim.noAsk,n1034_pure,n1919_pure] <;> rfl
def n1921 : Prim := .pair n379 n1920
theorem n1921_pure : n1921.noAsk=true := by simp only [n1921,Prim.noAsk,n379_pure,n1920_pure] <;> rfl
def n1922 : Prim := .comp n1 n1921
theorem n1922_pure : n1922.noAsk=true := by simp only [n1922,Prim.noAsk,n1_pure,n1921_pure] <;> rfl
def n1923 : Prim := .pair n1922 n1868
theorem n1923_pure : n1923.noAsk=true := by simp only [n1923,Prim.noAsk,n1922_pure,n1868_pure] <;> rfl
def n1924 : Prim := .pair n110 n1923
theorem n1924_pure : n1924.noAsk=true := by simp only [n1924,Prim.noAsk,n110_pure,n1923_pure] <;> rfl
def n1925 : Prim := .comp n1 n1924
theorem n1925_pure : n1925.noAsk=true := by simp only [n1925,Prim.noAsk,n1_pure,n1924_pure] <;> rfl
def n1926 : Prim := .pair n1041 n1925
theorem n1926_pure : n1926.noAsk=true := by simp only [n1926,Prim.noAsk,n1041_pure,n1925_pure] <;> rfl
def n1927 : Prim := .pair n110 n1926
theorem n1927_pure : n1927.noAsk=true := by simp only [n1927,Prim.noAsk,n110_pure,n1926_pure] <;> rfl
def n1928 : Prim := .comp n1 n1927
theorem n1928_pure : n1928.noAsk=true := by simp only [n1928,Prim.noAsk,n1_pure,n1927_pure] <;> rfl
def n1929 : Prim := .pair n1928 n1045
theorem n1929_pure : n1929.noAsk=true := by simp only [n1929,Prim.noAsk,n1928_pure,n1045_pure] <;> rfl
def n1930 : Prim := .pair n379 n1929
theorem n1930_pure : n1930.noAsk=true := by simp only [n1930,Prim.noAsk,n379_pure,n1929_pure] <;> rfl
def n1931 : Prim := .comp n1 n1930
theorem n1931_pure : n1931.noAsk=true := by simp only [n1931,Prim.noAsk,n1_pure,n1930_pure] <;> rfl
def n1932 : Prim := .pair n1038 n1931
theorem n1932_pure : n1932.noAsk=true := by simp only [n1932,Prim.noAsk,n1038_pure,n1931_pure] <;> rfl
def n1933 : Prim := .pair n114 n1932
theorem n1933_pure : n1933.noAsk=true := by simp only [n1933,Prim.noAsk,n114_pure,n1932_pure] <;> rfl
def n1934 : Prim := .comp n1 n1933
theorem n1934_pure : n1934.noAsk=true := by simp only [n1934,Prim.noAsk,n1_pure,n1933_pure] <;> rfl
def n1935 : Prim := .pair n1886 n1041
theorem n1935_pure : n1935.noAsk=true := by simp only [n1935,Prim.noAsk,n1886_pure,n1041_pure] <;> rfl
def n1936 : Prim := .pair n110 n1935
theorem n1936_pure : n1936.noAsk=true := by simp only [n1936,Prim.noAsk,n110_pure,n1935_pure] <;> rfl
def n1937 : Prim := .comp n1 n1936
theorem n1937_pure : n1937.noAsk=true := by simp only [n1937,Prim.noAsk,n1_pure,n1936_pure] <;> rfl
def n1938 : Prim := .pair n1368 n1937
theorem n1938_pure : n1938.noAsk=true := by simp only [n1938,Prim.noAsk,n1368_pure,n1937_pure] <;> rfl
def n1939 : Prim := .pair n379 n1938
theorem n1939_pure : n1939.noAsk=true := by simp only [n1939,Prim.noAsk,n379_pure,n1938_pure] <;> rfl
def n1940 : Prim := .comp n1 n1939
theorem n1940_pure : n1940.noAsk=true := by simp only [n1940,Prim.noAsk,n1_pure,n1939_pure] <;> rfl
def n1941 : Prim := .pair n1041 n1886
theorem n1941_pure : n1941.noAsk=true := by simp only [n1941,Prim.noAsk,n1041_pure,n1886_pure] <;> rfl
def n1942 : Prim := .pair n110 n1941
theorem n1942_pure : n1942.noAsk=true := by simp only [n1942,Prim.noAsk,n110_pure,n1941_pure] <;> rfl
def n1943 : Prim := .comp n1 n1942
theorem n1943_pure : n1943.noAsk=true := by simp only [n1943,Prim.noAsk,n1_pure,n1942_pure] <;> rfl
def n1944 : Prim := .pair n1368 n1943
theorem n1944_pure : n1944.noAsk=true := by simp only [n1944,Prim.noAsk,n1368_pure,n1943_pure] <;> rfl
def n1945 : Prim := .pair n379 n1944
theorem n1945_pure : n1945.noAsk=true := by simp only [n1945,Prim.noAsk,n379_pure,n1944_pure] <;> rfl
def n1946 : Prim := .comp n1 n1945
theorem n1946_pure : n1946.noAsk=true := by simp only [n1946,Prim.noAsk,n1_pure,n1945_pure] <;> rfl
def n1947 : Prim := .pair n1940 n1946
theorem n1947_pure : n1947.noAsk=true := by simp only [n1947,Prim.noAsk,n1940_pure,n1946_pure] <;> rfl
def n1948 : Prim := .pair n110 n1947
theorem n1948_pure : n1948.noAsk=true := by simp only [n1948,Prim.noAsk,n110_pure,n1947_pure] <;> rfl
def n1949 : Prim := .comp n1 n1948
theorem n1949_pure : n1949.noAsk=true := by simp only [n1949,Prim.noAsk,n1_pure,n1948_pure] <;> rfl
def n1950 : Prim := .pair n1065 n1949
theorem n1950_pure : n1950.noAsk=true := by simp only [n1950,Prim.noAsk,n1065_pure,n1949_pure] <;> rfl
def n1951 : Prim := .pair n379 n1950
theorem n1951_pure : n1951.noAsk=true := by simp only [n1951,Prim.noAsk,n379_pure,n1950_pure] <;> rfl
def n1952 : Prim := .comp n1 n1951
theorem n1952_pure : n1952.noAsk=true := by simp only [n1952,Prim.noAsk,n1_pure,n1951_pure] <;> rfl
def n1953 : Prim := .pair n1056 n1952
theorem n1953_pure : n1953.noAsk=true := by simp only [n1953,Prim.noAsk,n1056_pure,n1952_pure] <;> rfl
def n1954 : Prim := .pair n379 n1953
theorem n1954_pure : n1954.noAsk=true := by simp only [n1954,Prim.noAsk,n379_pure,n1953_pure] <;> rfl
def n1955 : Prim := .comp n1 n1954
theorem n1955_pure : n1955.noAsk=true := by simp only [n1955,Prim.noAsk,n1_pure,n1954_pure] <;> rfl
def n1956 : Prim := .pair n1080 n1955
theorem n1956_pure : n1956.noAsk=true := by simp only [n1956,Prim.noAsk,n1080_pure,n1955_pure] <;> rfl
def n1957 : Prim := .pair n379 n1956
theorem n1957_pure : n1957.noAsk=true := by simp only [n1957,Prim.noAsk,n379_pure,n1956_pure] <;> rfl
def n1958 : Prim := .comp n1 n1957
theorem n1958_pure : n1958.noAsk=true := by simp only [n1958,Prim.noAsk,n1_pure,n1957_pure] <;> rfl
def n1959 : Prim := .pair n1050 n1958
theorem n1959_pure : n1959.noAsk=true := by simp only [n1959,Prim.noAsk,n1050_pure,n1958_pure] <;> rfl
def n1960 : Prim := .pair n110 n1959
theorem n1960_pure : n1960.noAsk=true := by simp only [n1960,Prim.noAsk,n110_pure,n1959_pure] <;> rfl
def n1961 : Prim := .comp n1 n1960
theorem n1961_pure : n1961.noAsk=true := by simp only [n1961,Prim.noAsk,n1_pure,n1960_pure] <;> rfl
def n1962 : Prim := .pair n1934 n1961
theorem n1962_pure : n1962.noAsk=true := by simp only [n1962,Prim.noAsk,n1934_pure,n1961_pure] <;> rfl
def n1963 : Prim := .pair n379 n1962
theorem n1963_pure : n1963.noAsk=true := by simp only [n1963,Prim.noAsk,n379_pure,n1962_pure] <;> rfl
def n1964 : Prim := .comp n1 n1963
theorem n1964_pure : n1964.noAsk=true := by simp only [n1964,Prim.noAsk,n1_pure,n1963_pure] <;> rfl
def n1965 : Prim := .pair n1045 n1919
theorem n1965_pure : n1965.noAsk=true := by simp only [n1965,Prim.noAsk,n1045_pure,n1919_pure] <;> rfl
def n1966 : Prim := .pair n379 n1965
theorem n1966_pure : n1966.noAsk=true := by simp only [n1966,Prim.noAsk,n379_pure,n1965_pure] <;> rfl
def n1967 : Prim := .comp n1 n1966
theorem n1967_pure : n1967.noAsk=true := by simp only [n1967,Prim.noAsk,n1_pure,n1966_pure] <;> rfl
def n1968 : Prim := .pair n1967 n1868
theorem n1968_pure : n1968.noAsk=true := by simp only [n1968,Prim.noAsk,n1967_pure,n1868_pure] <;> rfl
def n1969 : Prim := .pair n110 n1968
theorem n1969_pure : n1969.noAsk=true := by simp only [n1969,Prim.noAsk,n110_pure,n1968_pure] <;> rfl
def n1970 : Prim := .comp n1 n1969
theorem n1970_pure : n1970.noAsk=true := by simp only [n1970,Prim.noAsk,n1_pure,n1969_pure] <;> rfl
def n1971 : Prim := .pair n1041 n1970
theorem n1971_pure : n1971.noAsk=true := by simp only [n1971,Prim.noAsk,n1041_pure,n1970_pure] <;> rfl
def n1972 : Prim := .pair n110 n1971
theorem n1972_pure : n1972.noAsk=true := by simp only [n1972,Prim.noAsk,n110_pure,n1971_pure] <;> rfl
def n1973 : Prim := .comp n1 n1972
theorem n1973_pure : n1973.noAsk=true := by simp only [n1973,Prim.noAsk,n1_pure,n1972_pure] <;> rfl
def n1974 : Prim := .pair n1973 n1045
theorem n1974_pure : n1974.noAsk=true := by simp only [n1974,Prim.noAsk,n1973_pure,n1045_pure] <;> rfl
def n1975 : Prim := .pair n379 n1974
theorem n1975_pure : n1975.noAsk=true := by simp only [n1975,Prim.noAsk,n379_pure,n1974_pure] <;> rfl
def n1976 : Prim := .comp n1 n1975
theorem n1976_pure : n1976.noAsk=true := by simp only [n1976,Prim.noAsk,n1_pure,n1975_pure] <;> rfl
def n1977 : Prim := .pair n1038 n1976
theorem n1977_pure : n1977.noAsk=true := by simp only [n1977,Prim.noAsk,n1038_pure,n1976_pure] <;> rfl
def n1978 : Prim := .pair n114 n1977
theorem n1978_pure : n1978.noAsk=true := by simp only [n1978,Prim.noAsk,n114_pure,n1977_pure] <;> rfl
def n1979 : Prim := .comp n1 n1978
theorem n1979_pure : n1979.noAsk=true := by simp only [n1979,Prim.noAsk,n1_pure,n1978_pure] <;> rfl
def n1980 : Prim := .pair n1886 n1370
theorem n1980_pure : n1980.noAsk=true := by simp only [n1980,Prim.noAsk,n1886_pure,n1370_pure] <;> rfl
def n1981 : Prim := .pair n110 n1980
theorem n1981_pure : n1981.noAsk=true := by simp only [n1981,Prim.noAsk,n110_pure,n1980_pure] <;> rfl
def n1982 : Prim := .comp n1 n1981
theorem n1982_pure : n1982.noAsk=true := by simp only [n1982,Prim.noAsk,n1_pure,n1981_pure] <;> rfl
def n1983 : Prim := .pair n1368 n1982
theorem n1983_pure : n1983.noAsk=true := by simp only [n1983,Prim.noAsk,n1368_pure,n1982_pure] <;> rfl
def n1984 : Prim := .pair n379 n1983
theorem n1984_pure : n1984.noAsk=true := by simp only [n1984,Prim.noAsk,n379_pure,n1983_pure] <;> rfl
def n1985 : Prim := .comp n1 n1984
theorem n1985_pure : n1985.noAsk=true := by simp only [n1985,Prim.noAsk,n1_pure,n1984_pure] <;> rfl
def n1986 : Prim := .pair n1370 n1886
theorem n1986_pure : n1986.noAsk=true := by simp only [n1986,Prim.noAsk,n1370_pure,n1886_pure] <;> rfl
def n1987 : Prim := .pair n110 n1986
theorem n1987_pure : n1987.noAsk=true := by simp only [n1987,Prim.noAsk,n110_pure,n1986_pure] <;> rfl
def n1988 : Prim := .comp n1 n1987
theorem n1988_pure : n1988.noAsk=true := by simp only [n1988,Prim.noAsk,n1_pure,n1987_pure] <;> rfl
def n1989 : Prim := .pair n1368 n1988
theorem n1989_pure : n1989.noAsk=true := by simp only [n1989,Prim.noAsk,n1368_pure,n1988_pure] <;> rfl
def n1990 : Prim := .pair n379 n1989
theorem n1990_pure : n1990.noAsk=true := by simp only [n1990,Prim.noAsk,n379_pure,n1989_pure] <;> rfl
def n1991 : Prim := .comp n1 n1990
theorem n1991_pure : n1991.noAsk=true := by simp only [n1991,Prim.noAsk,n1_pure,n1990_pure] <;> rfl
def n1992 : Prim := .pair n1985 n1991
theorem n1992_pure : n1992.noAsk=true := by simp only [n1992,Prim.noAsk,n1985_pure,n1991_pure] <;> rfl
def n1993 : Prim := .pair n110 n1992
theorem n1993_pure : n1993.noAsk=true := by simp only [n1993,Prim.noAsk,n110_pure,n1992_pure] <;> rfl
def n1994 : Prim := .comp n1 n1993
theorem n1994_pure : n1994.noAsk=true := by simp only [n1994,Prim.noAsk,n1_pure,n1993_pure] <;> rfl
def n1995 : Prim := .pair n1065 n1994
theorem n1995_pure : n1995.noAsk=true := by simp only [n1995,Prim.noAsk,n1065_pure,n1994_pure] <;> rfl
def n1996 : Prim := .pair n379 n1995
theorem n1996_pure : n1996.noAsk=true := by simp only [n1996,Prim.noAsk,n379_pure,n1995_pure] <;> rfl
def n1997 : Prim := .comp n1 n1996
theorem n1997_pure : n1997.noAsk=true := by simp only [n1997,Prim.noAsk,n1_pure,n1996_pure] <;> rfl
def n1998 : Prim := .pair n1056 n1997
theorem n1998_pure : n1998.noAsk=true := by simp only [n1998,Prim.noAsk,n1056_pure,n1997_pure] <;> rfl
def n1999 : Prim := .pair n379 n1998
theorem n1999_pure : n1999.noAsk=true := by simp only [n1999,Prim.noAsk,n379_pure,n1998_pure] <;> rfl
def n2000 : Prim := .comp n1 n1999
theorem n2000_pure : n2000.noAsk=true := by simp only [n2000,Prim.noAsk,n1_pure,n1999_pure] <;> rfl
def n2001 : Prim := .pair n1080 n2000
theorem n2001_pure : n2001.noAsk=true := by simp only [n2001,Prim.noAsk,n1080_pure,n2000_pure] <;> rfl
def n2002 : Prim := .pair n379 n2001
theorem n2002_pure : n2002.noAsk=true := by simp only [n2002,Prim.noAsk,n379_pure,n2001_pure] <;> rfl
def n2003 : Prim := .comp n1 n2002
theorem n2003_pure : n2003.noAsk=true := by simp only [n2003,Prim.noAsk,n1_pure,n2002_pure] <;> rfl
def n2004 : Prim := .pair n1050 n2003
theorem n2004_pure : n2004.noAsk=true := by simp only [n2004,Prim.noAsk,n1050_pure,n2003_pure] <;> rfl
def n2005 : Prim := .pair n110 n2004
theorem n2005_pure : n2005.noAsk=true := by simp only [n2005,Prim.noAsk,n110_pure,n2004_pure] <;> rfl
def n2006 : Prim := .comp n1 n2005
theorem n2006_pure : n2006.noAsk=true := by simp only [n2006,Prim.noAsk,n1_pure,n2005_pure] <;> rfl
def n2007 : Prim := .pair n1979 n2006
theorem n2007_pure : n2007.noAsk=true := by simp only [n2007,Prim.noAsk,n1979_pure,n2006_pure] <;> rfl
def n2008 : Prim := .pair n379 n2007
theorem n2008_pure : n2008.noAsk=true := by simp only [n2008,Prim.noAsk,n379_pure,n2007_pure] <;> rfl
def n2009 : Prim := .comp n1 n2008
theorem n2009_pure : n2009.noAsk=true := by simp only [n2009,Prim.noAsk,n1_pure,n2008_pure] <;> rfl
def n2010 : Prim := .pair n1047 n1919
theorem n2010_pure : n2010.noAsk=true := by simp only [n2010,Prim.noAsk,n1047_pure,n1919_pure] <;> rfl
def n2011 : Prim := .pair n379 n2010
theorem n2011_pure : n2011.noAsk=true := by simp only [n2011,Prim.noAsk,n379_pure,n2010_pure] <;> rfl
def n2012 : Prim := .comp n1 n2011
theorem n2012_pure : n2012.noAsk=true := by simp only [n2012,Prim.noAsk,n1_pure,n2011_pure] <;> rfl
def n2013 : Prim := .pair n2012 n1868
theorem n2013_pure : n2013.noAsk=true := by simp only [n2013,Prim.noAsk,n2012_pure,n1868_pure] <;> rfl
def n2014 : Prim := .pair n110 n2013
theorem n2014_pure : n2014.noAsk=true := by simp only [n2014,Prim.noAsk,n110_pure,n2013_pure] <;> rfl
def n2015 : Prim := .comp n1 n2014
theorem n2015_pure : n2015.noAsk=true := by simp only [n2015,Prim.noAsk,n1_pure,n2014_pure] <;> rfl
def n2016 : Prim := .pair n1041 n2015
theorem n2016_pure : n2016.noAsk=true := by simp only [n2016,Prim.noAsk,n1041_pure,n2015_pure] <;> rfl
def n2017 : Prim := .pair n110 n2016
theorem n2017_pure : n2017.noAsk=true := by simp only [n2017,Prim.noAsk,n110_pure,n2016_pure] <;> rfl
def n2018 : Prim := .comp n1 n2017
theorem n2018_pure : n2018.noAsk=true := by simp only [n2018,Prim.noAsk,n1_pure,n2017_pure] <;> rfl
def n2019 : Prim := .pair n2018 n1045
theorem n2019_pure : n2019.noAsk=true := by simp only [n2019,Prim.noAsk,n2018_pure,n1045_pure] <;> rfl
def n2020 : Prim := .pair n379 n2019
theorem n2020_pure : n2020.noAsk=true := by simp only [n2020,Prim.noAsk,n379_pure,n2019_pure] <;> rfl
def n2021 : Prim := .comp n1 n2020
theorem n2021_pure : n2021.noAsk=true := by simp only [n2021,Prim.noAsk,n1_pure,n2020_pure] <;> rfl
def n2022 : Prim := .pair n1038 n2021
theorem n2022_pure : n2022.noAsk=true := by simp only [n2022,Prim.noAsk,n1038_pure,n2021_pure] <;> rfl
def n2023 : Prim := .pair n114 n2022
theorem n2023_pure : n2023.noAsk=true := by simp only [n2023,Prim.noAsk,n114_pure,n2022_pure] <;> rfl
def n2024 : Prim := .comp n1 n2023
theorem n2024_pure : n2024.noAsk=true := by simp only [n2024,Prim.noAsk,n1_pure,n2023_pure] <;> rfl
def n2025 : Prim := .pair n1886 n1829
theorem n2025_pure : n2025.noAsk=true := by simp only [n2025,Prim.noAsk,n1886_pure,n1829_pure] <;> rfl
def n2026 : Prim := .pair n110 n2025
theorem n2026_pure : n2026.noAsk=true := by simp only [n2026,Prim.noAsk,n110_pure,n2025_pure] <;> rfl
def n2027 : Prim := .comp n1 n2026
theorem n2027_pure : n2027.noAsk=true := by simp only [n2027,Prim.noAsk,n1_pure,n2026_pure] <;> rfl
def n2028 : Prim := .pair n1368 n2027
theorem n2028_pure : n2028.noAsk=true := by simp only [n2028,Prim.noAsk,n1368_pure,n2027_pure] <;> rfl
def n2029 : Prim := .pair n379 n2028
theorem n2029_pure : n2029.noAsk=true := by simp only [n2029,Prim.noAsk,n379_pure,n2028_pure] <;> rfl
def n2030 : Prim := .comp n1 n2029
theorem n2030_pure : n2030.noAsk=true := by simp only [n2030,Prim.noAsk,n1_pure,n2029_pure] <;> rfl
def n2031 : Prim := .pair n1829 n1886
theorem n2031_pure : n2031.noAsk=true := by simp only [n2031,Prim.noAsk,n1829_pure,n1886_pure] <;> rfl
def n2032 : Prim := .pair n110 n2031
theorem n2032_pure : n2032.noAsk=true := by simp only [n2032,Prim.noAsk,n110_pure,n2031_pure] <;> rfl
def n2033 : Prim := .comp n1 n2032
theorem n2033_pure : n2033.noAsk=true := by simp only [n2033,Prim.noAsk,n1_pure,n2032_pure] <;> rfl
def n2034 : Prim := .pair n1368 n2033
theorem n2034_pure : n2034.noAsk=true := by simp only [n2034,Prim.noAsk,n1368_pure,n2033_pure] <;> rfl
def n2035 : Prim := .pair n379 n2034
theorem n2035_pure : n2035.noAsk=true := by simp only [n2035,Prim.noAsk,n379_pure,n2034_pure] <;> rfl
def n2036 : Prim := .comp n1 n2035
theorem n2036_pure : n2036.noAsk=true := by simp only [n2036,Prim.noAsk,n1_pure,n2035_pure] <;> rfl
def n2037 : Prim := .pair n2030 n2036
theorem n2037_pure : n2037.noAsk=true := by simp only [n2037,Prim.noAsk,n2030_pure,n2036_pure] <;> rfl
def n2038 : Prim := .pair n110 n2037
theorem n2038_pure : n2038.noAsk=true := by simp only [n2038,Prim.noAsk,n110_pure,n2037_pure] <;> rfl
def n2039 : Prim := .comp n1 n2038
theorem n2039_pure : n2039.noAsk=true := by simp only [n2039,Prim.noAsk,n1_pure,n2038_pure] <;> rfl
def n2040 : Prim := .pair n1065 n2039
theorem n2040_pure : n2040.noAsk=true := by simp only [n2040,Prim.noAsk,n1065_pure,n2039_pure] <;> rfl
def n2041 : Prim := .pair n379 n2040
theorem n2041_pure : n2041.noAsk=true := by simp only [n2041,Prim.noAsk,n379_pure,n2040_pure] <;> rfl
def n2042 : Prim := .comp n1 n2041
theorem n2042_pure : n2042.noAsk=true := by simp only [n2042,Prim.noAsk,n1_pure,n2041_pure] <;> rfl
def n2043 : Prim := .pair n1056 n2042
theorem n2043_pure : n2043.noAsk=true := by simp only [n2043,Prim.noAsk,n1056_pure,n2042_pure] <;> rfl
def n2044 : Prim := .pair n379 n2043
theorem n2044_pure : n2044.noAsk=true := by simp only [n2044,Prim.noAsk,n379_pure,n2043_pure] <;> rfl
def n2045 : Prim := .comp n1 n2044
theorem n2045_pure : n2045.noAsk=true := by simp only [n2045,Prim.noAsk,n1_pure,n2044_pure] <;> rfl
def n2046 : Prim := .pair n1080 n2045
theorem n2046_pure : n2046.noAsk=true := by simp only [n2046,Prim.noAsk,n1080_pure,n2045_pure] <;> rfl
def n2047 : Prim := .pair n379 n2046
theorem n2047_pure : n2047.noAsk=true := by simp only [n2047,Prim.noAsk,n379_pure,n2046_pure] <;> rfl
def n2048 : Prim := .comp n1 n2047
theorem n2048_pure : n2048.noAsk=true := by simp only [n2048,Prim.noAsk,n1_pure,n2047_pure] <;> rfl
def n2049 : Prim := .pair n1050 n2048
theorem n2049_pure : n2049.noAsk=true := by simp only [n2049,Prim.noAsk,n1050_pure,n2048_pure] <;> rfl
def n2050 : Prim := .pair n110 n2049
theorem n2050_pure : n2050.noAsk=true := by simp only [n2050,Prim.noAsk,n110_pure,n2049_pure] <;> rfl
def n2051 : Prim := .comp n1 n2050
theorem n2051_pure : n2051.noAsk=true := by simp only [n2051,Prim.noAsk,n1_pure,n2050_pure] <;> rfl
def n2052 : Prim := .pair n2024 n2051
theorem n2052_pure : n2052.noAsk=true := by simp only [n2052,Prim.noAsk,n2024_pure,n2051_pure] <;> rfl
def n2053 : Prim := .pair n379 n2052
theorem n2053_pure : n2053.noAsk=true := by simp only [n2053,Prim.noAsk,n379_pure,n2052_pure] <;> rfl
def n2054 : Prim := .comp n1 n2053
theorem n2054_pure : n2054.noAsk=true := by simp only [n2054,Prim.noAsk,n1_pure,n2053_pure] <;> rfl
def n2055 : Prim := .pair n95 n0
theorem n2055_pure : n2055.noAsk=true := by simp only [n2055,Prim.noAsk,n95_pure,n0_pure] <;> rfl
def n2056 : Prim := .comp n1 n2055
theorem n2056_pure : n2056.noAsk=true := by simp only [n2056,Prim.noAsk,n1_pure,n2055_pure] <;> rfl
def n2057 : Prim := .pair n2056 n1919
theorem n2057_pure : n2057.noAsk=true := by simp only [n2057,Prim.noAsk,n2056_pure,n1919_pure] <;> rfl
def n2058 : Prim := .pair n379 n2057
theorem n2058_pure : n2058.noAsk=true := by simp only [n2058,Prim.noAsk,n379_pure,n2057_pure] <;> rfl
def n2059 : Prim := .comp n1 n2058
theorem n2059_pure : n2059.noAsk=true := by simp only [n2059,Prim.noAsk,n1_pure,n2058_pure] <;> rfl
def n2060 : Prim := .pair n2059 n1045
theorem n2060_pure : n2060.noAsk=true := by simp only [n2060,Prim.noAsk,n2059_pure,n1045_pure] <;> rfl
def n2061 : Prim := .pair n379 n2060
theorem n2061_pure : n2061.noAsk=true := by simp only [n2061,Prim.noAsk,n379_pure,n2060_pure] <;> rfl
def n2062 : Prim := .comp n1 n2061
theorem n2062_pure : n2062.noAsk=true := by simp only [n2062,Prim.noAsk,n1_pure,n2061_pure] <;> rfl
def n2063 : Prim := .pair n1038 n2062
theorem n2063_pure : n2063.noAsk=true := by simp only [n2063,Prim.noAsk,n1038_pure,n2062_pure] <;> rfl
def n2064 : Prim := .pair n114 n2063
theorem n2064_pure : n2064.noAsk=true := by simp only [n2064,Prim.noAsk,n114_pure,n2063_pure] <;> rfl
def n2065 : Prim := .comp n1 n2064
theorem n2065_pure : n2065.noAsk=true := by simp only [n2065,Prim.noAsk,n1_pure,n2064_pure] <;> rfl
def n2066 : Prim := .pair n1154 n1038
theorem n2066_pure : n2066.noAsk=true := by simp only [n2066,Prim.noAsk,n1154_pure,n1038_pure] <;> rfl
def n2067 : Prim := .pair n110 n2066
theorem n2067_pure : n2067.noAsk=true := by simp only [n2067,Prim.noAsk,n110_pure,n2066_pure] <;> rfl
def n2068 : Prim := .comp n1 n2067
theorem n2068_pure : n2068.noAsk=true := by simp only [n2068,Prim.noAsk,n1_pure,n2067_pure] <;> rfl
def n2069 : Prim := .pair n1368 n2068
theorem n2069_pure : n2069.noAsk=true := by simp only [n2069,Prim.noAsk,n1368_pure,n2068_pure] <;> rfl
def n2070 : Prim := .pair n379 n2069
theorem n2070_pure : n2070.noAsk=true := by simp only [n2070,Prim.noAsk,n379_pure,n2069_pure] <;> rfl
def n2071 : Prim := .comp n1 n2070
theorem n2071_pure : n2071.noAsk=true := by simp only [n2071,Prim.noAsk,n1_pure,n2070_pure] <;> rfl
def n2072 : Prim := .pair n110 n1207
theorem n2072_pure : n2072.noAsk=true := by simp only [n2072,Prim.noAsk,n110_pure,n1207_pure] <;> rfl
def n2073 : Prim := .comp n1 n2072
theorem n2073_pure : n2073.noAsk=true := by simp only [n2073,Prim.noAsk,n1_pure,n2072_pure] <;> rfl
def n2074 : Prim := .pair n1368 n2073
theorem n2074_pure : n2074.noAsk=true := by simp only [n2074,Prim.noAsk,n1368_pure,n2073_pure] <;> rfl
def n2075 : Prim := .pair n379 n2074
theorem n2075_pure : n2075.noAsk=true := by simp only [n2075,Prim.noAsk,n379_pure,n2074_pure] <;> rfl
def n2076 : Prim := .comp n1 n2075
theorem n2076_pure : n2076.noAsk=true := by simp only [n2076,Prim.noAsk,n1_pure,n2075_pure] <;> rfl
def n2077 : Prim := .pair n2071 n2076
theorem n2077_pure : n2077.noAsk=true := by simp only [n2077,Prim.noAsk,n2071_pure,n2076_pure] <;> rfl
def n2078 : Prim := .pair n110 n2077
theorem n2078_pure : n2078.noAsk=true := by simp only [n2078,Prim.noAsk,n110_pure,n2077_pure] <;> rfl
def n2079 : Prim := .comp n1 n2078
theorem n2079_pure : n2079.noAsk=true := by simp only [n2079,Prim.noAsk,n1_pure,n2078_pure] <;> rfl
def n2080 : Prim := .pair n1065 n2079
theorem n2080_pure : n2080.noAsk=true := by simp only [n2080,Prim.noAsk,n1065_pure,n2079_pure] <;> rfl
def n2081 : Prim := .pair n379 n2080
theorem n2081_pure : n2081.noAsk=true := by simp only [n2081,Prim.noAsk,n379_pure,n2080_pure] <;> rfl
def n2082 : Prim := .comp n1 n2081
theorem n2082_pure : n2082.noAsk=true := by simp only [n2082,Prim.noAsk,n1_pure,n2081_pure] <;> rfl
def n2083 : Prim := .pair n1056 n2082
theorem n2083_pure : n2083.noAsk=true := by simp only [n2083,Prim.noAsk,n1056_pure,n2082_pure] <;> rfl
def n2084 : Prim := .pair n379 n2083
theorem n2084_pure : n2084.noAsk=true := by simp only [n2084,Prim.noAsk,n379_pure,n2083_pure] <;> rfl
def n2085 : Prim := .comp n1 n2084
theorem n2085_pure : n2085.noAsk=true := by simp only [n2085,Prim.noAsk,n1_pure,n2084_pure] <;> rfl
def n2086 : Prim := .pair n1080 n2085
theorem n2086_pure : n2086.noAsk=true := by simp only [n2086,Prim.noAsk,n1080_pure,n2085_pure] <;> rfl
def n2087 : Prim := .pair n379 n2086
theorem n2087_pure : n2087.noAsk=true := by simp only [n2087,Prim.noAsk,n379_pure,n2086_pure] <;> rfl
def n2088 : Prim := .comp n1 n2087
theorem n2088_pure : n2088.noAsk=true := by simp only [n2088,Prim.noAsk,n1_pure,n2087_pure] <;> rfl
def n2089 : Prim := .pair n1050 n2088
theorem n2089_pure : n2089.noAsk=true := by simp only [n2089,Prim.noAsk,n1050_pure,n2088_pure] <;> rfl
def n2090 : Prim := .pair n110 n2089
theorem n2090_pure : n2090.noAsk=true := by simp only [n2090,Prim.noAsk,n110_pure,n2089_pure] <;> rfl
def n2091 : Prim := .comp n1 n2090
theorem n2091_pure : n2091.noAsk=true := by simp only [n2091,Prim.noAsk,n1_pure,n2090_pure] <;> rfl
def n2092 : Prim := .pair n2065 n2091
theorem n2092_pure : n2092.noAsk=true := by simp only [n2092,Prim.noAsk,n2065_pure,n2091_pure] <;> rfl
def n2093 : Prim := .pair n379 n2092
theorem n2093_pure : n2093.noAsk=true := by simp only [n2093,Prim.noAsk,n379_pure,n2092_pure] <;> rfl
def n2094 : Prim := .comp n1 n2093
theorem n2094_pure : n2094.noAsk=true := by simp only [n2094,Prim.noAsk,n1_pure,n2093_pure] <;> rfl
def n2095 : Prim := .pair n1227 n1919
theorem n2095_pure : n2095.noAsk=true := by simp only [n2095,Prim.noAsk,n1227_pure,n1919_pure] <;> rfl
def n2096 : Prim := .pair n379 n2095
theorem n2096_pure : n2096.noAsk=true := by simp only [n2096,Prim.noAsk,n379_pure,n2095_pure] <;> rfl
def n2097 : Prim := .comp n1 n2096
theorem n2097_pure : n2097.noAsk=true := by simp only [n2097,Prim.noAsk,n1_pure,n2096_pure] <;> rfl
def n2098 : Prim := .pair n2056 n2097
theorem n2098_pure : n2098.noAsk=true := by simp only [n2098,Prim.noAsk,n2056_pure,n2097_pure] <;> rfl
def n2099 : Prim := .pair n379 n2098
theorem n2099_pure : n2099.noAsk=true := by simp only [n2099,Prim.noAsk,n379_pure,n2098_pure] <;> rfl
def n2100 : Prim := .comp n1 n2099
theorem n2100_pure : n2100.noAsk=true := by simp only [n2100,Prim.noAsk,n1_pure,n2099_pure] <;> rfl
def n2101 : Prim := .pair n2100 n1045
theorem n2101_pure : n2101.noAsk=true := by simp only [n2101,Prim.noAsk,n2100_pure,n1045_pure] <;> rfl
def n2102 : Prim := .pair n379 n2101
theorem n2102_pure : n2102.noAsk=true := by simp only [n2102,Prim.noAsk,n379_pure,n2101_pure] <;> rfl
def n2103 : Prim := .comp n1 n2102
theorem n2103_pure : n2103.noAsk=true := by simp only [n2103,Prim.noAsk,n1_pure,n2102_pure] <;> rfl
def n2104 : Prim := .pair n1038 n2103
theorem n2104_pure : n2104.noAsk=true := by simp only [n2104,Prim.noAsk,n1038_pure,n2103_pure] <;> rfl
def n2105 : Prim := .pair n114 n2104
theorem n2105_pure : n2105.noAsk=true := by simp only [n2105,Prim.noAsk,n114_pure,n2104_pure] <;> rfl
def n2106 : Prim := .comp n1 n2105
theorem n2106_pure : n2106.noAsk=true := by simp only [n2106,Prim.noAsk,n1_pure,n2105_pure] <;> rfl
def n2107 : Prim := .pair n1154 n1041
theorem n2107_pure : n2107.noAsk=true := by simp only [n2107,Prim.noAsk,n1154_pure,n1041_pure] <;> rfl
def n2108 : Prim := .pair n110 n2107
theorem n2108_pure : n2108.noAsk=true := by simp only [n2108,Prim.noAsk,n110_pure,n2107_pure] <;> rfl
def n2109 : Prim := .comp n1 n2108
theorem n2109_pure : n2109.noAsk=true := by simp only [n2109,Prim.noAsk,n1_pure,n2108_pure] <;> rfl
def n2110 : Prim := .pair n1368 n2109
theorem n2110_pure : n2110.noAsk=true := by simp only [n2110,Prim.noAsk,n1368_pure,n2109_pure] <;> rfl
def n2111 : Prim := .pair n379 n2110
theorem n2111_pure : n2111.noAsk=true := by simp only [n2111,Prim.noAsk,n379_pure,n2110_pure] <;> rfl
def n2112 : Prim := .comp n1 n2111
theorem n2112_pure : n2112.noAsk=true := by simp only [n2112,Prim.noAsk,n1_pure,n2111_pure] <;> rfl
def n2113 : Prim := .pair n1041 n1154
theorem n2113_pure : n2113.noAsk=true := by simp only [n2113,Prim.noAsk,n1041_pure,n1154_pure] <;> rfl
def n2114 : Prim := .pair n110 n2113
theorem n2114_pure : n2114.noAsk=true := by simp only [n2114,Prim.noAsk,n110_pure,n2113_pure] <;> rfl
def n2115 : Prim := .comp n1 n2114
theorem n2115_pure : n2115.noAsk=true := by simp only [n2115,Prim.noAsk,n1_pure,n2114_pure] <;> rfl
def n2116 : Prim := .pair n1368 n2115
theorem n2116_pure : n2116.noAsk=true := by simp only [n2116,Prim.noAsk,n1368_pure,n2115_pure] <;> rfl
def n2117 : Prim := .pair n379 n2116
theorem n2117_pure : n2117.noAsk=true := by simp only [n2117,Prim.noAsk,n379_pure,n2116_pure] <;> rfl
def n2118 : Prim := .comp n1 n2117
theorem n2118_pure : n2118.noAsk=true := by simp only [n2118,Prim.noAsk,n1_pure,n2117_pure] <;> rfl
def n2119 : Prim := .pair n2112 n2118
theorem n2119_pure : n2119.noAsk=true := by simp only [n2119,Prim.noAsk,n2112_pure,n2118_pure] <;> rfl
def n2120 : Prim := .pair n110 n2119
theorem n2120_pure : n2120.noAsk=true := by simp only [n2120,Prim.noAsk,n110_pure,n2119_pure] <;> rfl
def n2121 : Prim := .comp n1 n2120
theorem n2121_pure : n2121.noAsk=true := by simp only [n2121,Prim.noAsk,n1_pure,n2120_pure] <;> rfl
def n2122 : Prim := .pair n1065 n2121
theorem n2122_pure : n2122.noAsk=true := by simp only [n2122,Prim.noAsk,n1065_pure,n2121_pure] <;> rfl
def n2123 : Prim := .pair n379 n2122
theorem n2123_pure : n2123.noAsk=true := by simp only [n2123,Prim.noAsk,n379_pure,n2122_pure] <;> rfl
def n2124 : Prim := .comp n1 n2123
theorem n2124_pure : n2124.noAsk=true := by simp only [n2124,Prim.noAsk,n1_pure,n2123_pure] <;> rfl
def n2125 : Prim := .pair n1056 n2124
theorem n2125_pure : n2125.noAsk=true := by simp only [n2125,Prim.noAsk,n1056_pure,n2124_pure] <;> rfl
def n2126 : Prim := .pair n379 n2125
theorem n2126_pure : n2126.noAsk=true := by simp only [n2126,Prim.noAsk,n379_pure,n2125_pure] <;> rfl
def n2127 : Prim := .comp n1 n2126
theorem n2127_pure : n2127.noAsk=true := by simp only [n2127,Prim.noAsk,n1_pure,n2126_pure] <;> rfl
def n2128 : Prim := .pair n1080 n2127
theorem n2128_pure : n2128.noAsk=true := by simp only [n2128,Prim.noAsk,n1080_pure,n2127_pure] <;> rfl
def n2129 : Prim := .pair n379 n2128
theorem n2129_pure : n2129.noAsk=true := by simp only [n2129,Prim.noAsk,n379_pure,n2128_pure] <;> rfl
def n2130 : Prim := .comp n1 n2129
theorem n2130_pure : n2130.noAsk=true := by simp only [n2130,Prim.noAsk,n1_pure,n2129_pure] <;> rfl
def n2131 : Prim := .pair n1050 n2130
theorem n2131_pure : n2131.noAsk=true := by simp only [n2131,Prim.noAsk,n1050_pure,n2130_pure] <;> rfl
def n2132 : Prim := .pair n110 n2131
theorem n2132_pure : n2132.noAsk=true := by simp only [n2132,Prim.noAsk,n110_pure,n2131_pure] <;> rfl
def n2133 : Prim := .comp n1 n2132
theorem n2133_pure : n2133.noAsk=true := by simp only [n2133,Prim.noAsk,n1_pure,n2132_pure] <;> rfl
def n2134 : Prim := .pair n2106 n2133
theorem n2134_pure : n2134.noAsk=true := by simp only [n2134,Prim.noAsk,n2106_pure,n2133_pure] <;> rfl
def n2135 : Prim := .pair n379 n2134
theorem n2135_pure : n2135.noAsk=true := by simp only [n2135,Prim.noAsk,n379_pure,n2134_pure] <;> rfl
def n2136 : Prim := .comp n1 n2135
theorem n2136_pure : n2136.noAsk=true := by simp only [n2136,Prim.noAsk,n1_pure,n2135_pure] <;> rfl
def n2137 : Prim := .pair n1136 n1919
theorem n2137_pure : n2137.noAsk=true := by simp only [n2137,Prim.noAsk,n1136_pure,n1919_pure] <;> rfl
def n2138 : Prim := .pair n379 n2137
theorem n2138_pure : n2138.noAsk=true := by simp only [n2138,Prim.noAsk,n379_pure,n2137_pure] <;> rfl
def n2139 : Prim := .comp n1 n2138
theorem n2139_pure : n2139.noAsk=true := by simp only [n2139,Prim.noAsk,n1_pure,n2138_pure] <;> rfl
def n2140 : Prim := .pair n2056 n2139
theorem n2140_pure : n2140.noAsk=true := by simp only [n2140,Prim.noAsk,n2056_pure,n2139_pure] <;> rfl
def n2141 : Prim := .pair n379 n2140
theorem n2141_pure : n2141.noAsk=true := by simp only [n2141,Prim.noAsk,n379_pure,n2140_pure] <;> rfl
def n2142 : Prim := .comp n1 n2141
theorem n2142_pure : n2142.noAsk=true := by simp only [n2142,Prim.noAsk,n1_pure,n2141_pure] <;> rfl
def n2143 : Prim := .pair n2142 n1045
theorem n2143_pure : n2143.noAsk=true := by simp only [n2143,Prim.noAsk,n2142_pure,n1045_pure] <;> rfl
def n2144 : Prim := .pair n379 n2143
theorem n2144_pure : n2144.noAsk=true := by simp only [n2144,Prim.noAsk,n379_pure,n2143_pure] <;> rfl
def n2145 : Prim := .comp n1 n2144
theorem n2145_pure : n2145.noAsk=true := by simp only [n2145,Prim.noAsk,n1_pure,n2144_pure] <;> rfl
def n2146 : Prim := .pair n1038 n2145
theorem n2146_pure : n2146.noAsk=true := by simp only [n2146,Prim.noAsk,n1038_pure,n2145_pure] <;> rfl
def n2147 : Prim := .pair n114 n2146
theorem n2147_pure : n2147.noAsk=true := by simp only [n2147,Prim.noAsk,n114_pure,n2146_pure] <;> rfl
def n2148 : Prim := .comp n1 n2147
theorem n2148_pure : n2148.noAsk=true := by simp only [n2148,Prim.noAsk,n1_pure,n2147_pure] <;> rfl
def n2149 : Prim := .pair n1133 n1919
theorem n2149_pure : n2149.noAsk=true := by simp only [n2149,Prim.noAsk,n1133_pure,n1919_pure] <;> rfl
def n2150 : Prim := .pair n379 n2149
theorem n2150_pure : n2150.noAsk=true := by simp only [n2150,Prim.noAsk,n379_pure,n2149_pure] <;> rfl
def n2151 : Prim := .comp n1 n2150
theorem n2151_pure : n2151.noAsk=true := by simp only [n2151,Prim.noAsk,n1_pure,n2150_pure] <;> rfl
def n2152 : Prim := .pair n2151 n1038
theorem n2152_pure : n2152.noAsk=true := by simp only [n2152,Prim.noAsk,n2151_pure,n1038_pure] <;> rfl
def n2153 : Prim := .pair n110 n2152
theorem n2153_pure : n2153.noAsk=true := by simp only [n2153,Prim.noAsk,n110_pure,n2152_pure] <;> rfl
def n2154 : Prim := .comp n1 n2153
theorem n2154_pure : n2154.noAsk=true := by simp only [n2154,Prim.noAsk,n1_pure,n2153_pure] <;> rfl
def n2155 : Prim := .pair n1368 n2154
theorem n2155_pure : n2155.noAsk=true := by simp only [n2155,Prim.noAsk,n1368_pure,n2154_pure] <;> rfl
def n2156 : Prim := .pair n379 n2155
theorem n2156_pure : n2156.noAsk=true := by simp only [n2156,Prim.noAsk,n379_pure,n2155_pure] <;> rfl
def n2157 : Prim := .comp n1 n2156
theorem n2157_pure : n2157.noAsk=true := by simp only [n2157,Prim.noAsk,n1_pure,n2156_pure] <;> rfl
def n2158 : Prim := .pair n1038 n2151
theorem n2158_pure : n2158.noAsk=true := by simp only [n2158,Prim.noAsk,n1038_pure,n2151_pure] <;> rfl
def n2159 : Prim := .pair n110 n2158
theorem n2159_pure : n2159.noAsk=true := by simp only [n2159,Prim.noAsk,n110_pure,n2158_pure] <;> rfl
def n2160 : Prim := .comp n1 n2159
theorem n2160_pure : n2160.noAsk=true := by simp only [n2160,Prim.noAsk,n1_pure,n2159_pure] <;> rfl
def n2161 : Prim := .pair n1368 n2160
theorem n2161_pure : n2161.noAsk=true := by simp only [n2161,Prim.noAsk,n1368_pure,n2160_pure] <;> rfl
def n2162 : Prim := .pair n379 n2161
theorem n2162_pure : n2162.noAsk=true := by simp only [n2162,Prim.noAsk,n379_pure,n2161_pure] <;> rfl
def n2163 : Prim := .comp n1 n2162
theorem n2163_pure : n2163.noAsk=true := by simp only [n2163,Prim.noAsk,n1_pure,n2162_pure] <;> rfl
def n2164 : Prim := .pair n2157 n2163
theorem n2164_pure : n2164.noAsk=true := by simp only [n2164,Prim.noAsk,n2157_pure,n2163_pure] <;> rfl
def n2165 : Prim := .pair n110 n2164
theorem n2165_pure : n2165.noAsk=true := by simp only [n2165,Prim.noAsk,n110_pure,n2164_pure] <;> rfl
def n2166 : Prim := .comp n1 n2165
theorem n2166_pure : n2166.noAsk=true := by simp only [n2166,Prim.noAsk,n1_pure,n2165_pure] <;> rfl
def n2167 : Prim := .pair n1065 n2166
theorem n2167_pure : n2167.noAsk=true := by simp only [n2167,Prim.noAsk,n1065_pure,n2166_pure] <;> rfl
def n2168 : Prim := .pair n379 n2167
theorem n2168_pure : n2168.noAsk=true := by simp only [n2168,Prim.noAsk,n379_pure,n2167_pure] <;> rfl
def n2169 : Prim := .comp n1 n2168
theorem n2169_pure : n2169.noAsk=true := by simp only [n2169,Prim.noAsk,n1_pure,n2168_pure] <;> rfl
def n2170 : Prim := .pair n1056 n2169
theorem n2170_pure : n2170.noAsk=true := by simp only [n2170,Prim.noAsk,n1056_pure,n2169_pure] <;> rfl
def n2171 : Prim := .pair n379 n2170
theorem n2171_pure : n2171.noAsk=true := by simp only [n2171,Prim.noAsk,n379_pure,n2170_pure] <;> rfl
def n2172 : Prim := .comp n1 n2171
theorem n2172_pure : n2172.noAsk=true := by simp only [n2172,Prim.noAsk,n1_pure,n2171_pure] <;> rfl
def n2173 : Prim := .pair n1080 n2172
theorem n2173_pure : n2173.noAsk=true := by simp only [n2173,Prim.noAsk,n1080_pure,n2172_pure] <;> rfl
def n2174 : Prim := .pair n379 n2173
theorem n2174_pure : n2174.noAsk=true := by simp only [n2174,Prim.noAsk,n379_pure,n2173_pure] <;> rfl
def n2175 : Prim := .comp n1 n2174
theorem n2175_pure : n2175.noAsk=true := by simp only [n2175,Prim.noAsk,n1_pure,n2174_pure] <;> rfl
def n2176 : Prim := .pair n1050 n2175
theorem n2176_pure : n2176.noAsk=true := by simp only [n2176,Prim.noAsk,n1050_pure,n2175_pure] <;> rfl
def n2177 : Prim := .pair n110 n2176
theorem n2177_pure : n2177.noAsk=true := by simp only [n2177,Prim.noAsk,n110_pure,n2176_pure] <;> rfl
def n2178 : Prim := .comp n1 n2177
theorem n2178_pure : n2178.noAsk=true := by simp only [n2178,Prim.noAsk,n1_pure,n2177_pure] <;> rfl
def n2179 : Prim := .pair n2148 n2178
theorem n2179_pure : n2179.noAsk=true := by simp only [n2179,Prim.noAsk,n2148_pure,n2178_pure] <;> rfl
def n2180 : Prim := .pair n379 n2179
theorem n2180_pure : n2180.noAsk=true := by simp only [n2180,Prim.noAsk,n379_pure,n2179_pure] <;> rfl
def n2181 : Prim := .comp n1 n2180
theorem n2181_pure : n2181.noAsk=true := by simp only [n2181,Prim.noAsk,n1_pure,n2180_pure] <;> rfl
def n2182 : Prim := .pair n1757 n2139
theorem n2182_pure : n2182.noAsk=true := by simp only [n2182,Prim.noAsk,n1757_pure,n2139_pure] <;> rfl
def n2183 : Prim := .pair n110 n2182
theorem n2183_pure : n2183.noAsk=true := by simp only [n2183,Prim.noAsk,n110_pure,n2182_pure] <;> rfl
def n2184 : Prim := .comp n1 n2183
theorem n2184_pure : n2184.noAsk=true := by simp only [n2184,Prim.noAsk,n1_pure,n2183_pure] <;> rfl
def n2185 : Prim := .pair n1145 n2184
theorem n2185_pure : n2185.noAsk=true := by simp only [n2185,Prim.noAsk,n1145_pure,n2184_pure] <;> rfl
def n2186 : Prim := .pair n379 n2185
theorem n2186_pure : n2186.noAsk=true := by simp only [n2186,Prim.noAsk,n379_pure,n2185_pure] <;> rfl
def n2187 : Prim := .comp n1 n2186
theorem n2187_pure : n2187.noAsk=true := by simp only [n2187,Prim.noAsk,n1_pure,n2186_pure] <;> rfl
def n2188 : Prim := .pair n2187 n1045
theorem n2188_pure : n2188.noAsk=true := by simp only [n2188,Prim.noAsk,n2187_pure,n1045_pure] <;> rfl
def n2189 : Prim := .pair n379 n2188
theorem n2189_pure : n2189.noAsk=true := by simp only [n2189,Prim.noAsk,n379_pure,n2188_pure] <;> rfl
def n2190 : Prim := .comp n1 n2189
theorem n2190_pure : n2190.noAsk=true := by simp only [n2190,Prim.noAsk,n1_pure,n2189_pure] <;> rfl
def n2191 : Prim := .pair n1038 n2190
theorem n2191_pure : n2191.noAsk=true := by simp only [n2191,Prim.noAsk,n1038_pure,n2190_pure] <;> rfl
def n2192 : Prim := .pair n114 n2191
theorem n2192_pure : n2192.noAsk=true := by simp only [n2192,Prim.noAsk,n114_pure,n2191_pure] <;> rfl
def n2193 : Prim := .comp n1 n2192
theorem n2193_pure : n2193.noAsk=true := by simp only [n2193,Prim.noAsk,n1_pure,n2192_pure] <;> rfl
def n2194 : Prim := .pair n1056 n2172
theorem n2194_pure : n2194.noAsk=true := by simp only [n2194,Prim.noAsk,n1056_pure,n2172_pure] <;> rfl
def n2195 : Prim := .pair n379 n2194
theorem n2195_pure : n2195.noAsk=true := by simp only [n2195,Prim.noAsk,n379_pure,n2194_pure] <;> rfl
def n2196 : Prim := .comp n1 n2195
theorem n2196_pure : n2196.noAsk=true := by simp only [n2196,Prim.noAsk,n1_pure,n2195_pure] <;> rfl
def n2197 : Prim := .pair n1080 n2196
theorem n2197_pure : n2197.noAsk=true := by simp only [n2197,Prim.noAsk,n1080_pure,n2196_pure] <;> rfl
def n2198 : Prim := .pair n379 n2197
theorem n2198_pure : n2198.noAsk=true := by simp only [n2198,Prim.noAsk,n379_pure,n2197_pure] <;> rfl
def n2199 : Prim := .comp n1 n2198
theorem n2199_pure : n2199.noAsk=true := by simp only [n2199,Prim.noAsk,n1_pure,n2198_pure] <;> rfl
def n2200 : Prim := .pair n1050 n2199
theorem n2200_pure : n2200.noAsk=true := by simp only [n2200,Prim.noAsk,n1050_pure,n2199_pure] <;> rfl
def n2201 : Prim := .pair n110 n2200
theorem n2201_pure : n2201.noAsk=true := by simp only [n2201,Prim.noAsk,n110_pure,n2200_pure] <;> rfl
def n2202 : Prim := .comp n1 n2201
theorem n2202_pure : n2202.noAsk=true := by simp only [n2202,Prim.noAsk,n1_pure,n2201_pure] <;> rfl
def n2203 : Prim := .pair n2193 n2202
theorem n2203_pure : n2203.noAsk=true := by simp only [n2203,Prim.noAsk,n2193_pure,n2202_pure] <;> rfl
def n2204 : Prim := .pair n379 n2203
theorem n2204_pure : n2204.noAsk=true := by simp only [n2204,Prim.noAsk,n379_pure,n2203_pure] <;> rfl
def n2205 : Prim := .comp n1 n2204
theorem n2205_pure : n2205.noAsk=true := by simp only [n2205,Prim.noAsk,n1_pure,n2204_pure] <;> rfl
def n2206 : Prim := .pair n2181 n2205
theorem n2206_pure : n2206.noAsk=true := by simp only [n2206,Prim.noAsk,n2181_pure,n2205_pure] <;> rfl
def n2207 : Prim := .pair n110 n2206
theorem n2207_pure : n2207.noAsk=true := by simp only [n2207,Prim.noAsk,n110_pure,n2206_pure] <;> rfl
def n2208 : Prim := .comp n1 n2207
theorem n2208_pure : n2208.noAsk=true := by simp only [n2208,Prim.noAsk,n1_pure,n2207_pure] <;> rfl
def n2209 : Prim := .pair n1065 n2208
theorem n2209_pure : n2209.noAsk=true := by simp only [n2209,Prim.noAsk,n1065_pure,n2208_pure] <;> rfl
def n2210 : Prim := .pair n379 n2209
theorem n2210_pure : n2210.noAsk=true := by simp only [n2210,Prim.noAsk,n379_pure,n2209_pure] <;> rfl
def n2211 : Prim := .comp n1 n2210
theorem n2211_pure : n2211.noAsk=true := by simp only [n2211,Prim.noAsk,n1_pure,n2210_pure] <;> rfl
def n2212 : Prim := .pair n2211 n1045
theorem n2212_pure : n2212.noAsk=true := by simp only [n2212,Prim.noAsk,n2211_pure,n1045_pure] <;> rfl
def n2213 : Prim := .pair n379 n2212
theorem n2213_pure : n2213.noAsk=true := by simp only [n2213,Prim.noAsk,n379_pure,n2212_pure] <;> rfl
def n2214 : Prim := .comp n1 n2213
theorem n2214_pure : n2214.noAsk=true := by simp only [n2214,Prim.noAsk,n1_pure,n2213_pure] <;> rfl
def n2215 : Prim := .pair n1038 n2214
theorem n2215_pure : n2215.noAsk=true := by simp only [n2215,Prim.noAsk,n1038_pure,n2214_pure] <;> rfl
def n2216 : Prim := .pair n114 n2215
theorem n2216_pure : n2216.noAsk=true := by simp only [n2216,Prim.noAsk,n114_pure,n2215_pure] <;> rfl
def n2217 : Prim := .comp n1 n2216
theorem n2217_pure : n2217.noAsk=true := by simp only [n2217,Prim.noAsk,n1_pure,n2216_pure] <;> rfl
def n2218 : Prim := .pair n1056 n2127
theorem n2218_pure : n2218.noAsk=true := by simp only [n2218,Prim.noAsk,n1056_pure,n2127_pure] <;> rfl
def n2219 : Prim := .pair n379 n2218
theorem n2219_pure : n2219.noAsk=true := by simp only [n2219,Prim.noAsk,n379_pure,n2218_pure] <;> rfl
def n2220 : Prim := .comp n1 n2219
theorem n2220_pure : n2220.noAsk=true := by simp only [n2220,Prim.noAsk,n1_pure,n2219_pure] <;> rfl
def n2221 : Prim := .pair n1080 n2220
theorem n2221_pure : n2221.noAsk=true := by simp only [n2221,Prim.noAsk,n1080_pure,n2220_pure] <;> rfl
def n2222 : Prim := .pair n379 n2221
theorem n2222_pure : n2222.noAsk=true := by simp only [n2222,Prim.noAsk,n379_pure,n2221_pure] <;> rfl
def n2223 : Prim := .comp n1 n2222
theorem n2223_pure : n2223.noAsk=true := by simp only [n2223,Prim.noAsk,n1_pure,n2222_pure] <;> rfl
def n2224 : Prim := .pair n1050 n2223
theorem n2224_pure : n2224.noAsk=true := by simp only [n2224,Prim.noAsk,n1050_pure,n2223_pure] <;> rfl
def n2225 : Prim := .pair n110 n2224
theorem n2225_pure : n2225.noAsk=true := by simp only [n2225,Prim.noAsk,n110_pure,n2224_pure] <;> rfl
def n2226 : Prim := .comp n1 n2225
theorem n2226_pure : n2226.noAsk=true := by simp only [n2226,Prim.noAsk,n1_pure,n2225_pure] <;> rfl
def n2227 : Prim := .pair n2217 n2226
theorem n2227_pure : n2227.noAsk=true := by simp only [n2227,Prim.noAsk,n2217_pure,n2226_pure] <;> rfl
def n2228 : Prim := .pair n379 n2227
theorem n2228_pure : n2228.noAsk=true := by simp only [n2228,Prim.noAsk,n379_pure,n2227_pure] <;> rfl
def n2229 : Prim := .comp n1 n2228
theorem n2229_pure : n2229.noAsk=true := by simp only [n2229,Prim.noAsk,n1_pure,n2228_pure] <;> rfl
def n2230 : Prim := .pair n2136 n2229
theorem n2230_pure : n2230.noAsk=true := by simp only [n2230,Prim.noAsk,n2136_pure,n2229_pure] <;> rfl
def n2231 : Prim := .pair n110 n2230
theorem n2231_pure : n2231.noAsk=true := by simp only [n2231,Prim.noAsk,n110_pure,n2230_pure] <;> rfl
def n2232 : Prim := .comp n1 n2231
theorem n2232_pure : n2232.noAsk=true := by simp only [n2232,Prim.noAsk,n1_pure,n2231_pure] <;> rfl
def n2233 : Prim := .pair n1065 n2232
theorem n2233_pure : n2233.noAsk=true := by simp only [n2233,Prim.noAsk,n1065_pure,n2232_pure] <;> rfl
def n2234 : Prim := .pair n379 n2233
theorem n2234_pure : n2234.noAsk=true := by simp only [n2234,Prim.noAsk,n379_pure,n2233_pure] <;> rfl
def n2235 : Prim := .comp n1 n2234
theorem n2235_pure : n2235.noAsk=true := by simp only [n2235,Prim.noAsk,n1_pure,n2234_pure] <;> rfl
def n2236 : Prim := .pair n2235 n1045
theorem n2236_pure : n2236.noAsk=true := by simp only [n2236,Prim.noAsk,n2235_pure,n1045_pure] <;> rfl
def n2237 : Prim := .pair n379 n2236
theorem n2237_pure : n2237.noAsk=true := by simp only [n2237,Prim.noAsk,n379_pure,n2236_pure] <;> rfl
def n2238 : Prim := .comp n1 n2237
theorem n2238_pure : n2238.noAsk=true := by simp only [n2238,Prim.noAsk,n1_pure,n2237_pure] <;> rfl
def n2239 : Prim := .pair n1038 n2238
theorem n2239_pure : n2239.noAsk=true := by simp only [n2239,Prim.noAsk,n1038_pure,n2238_pure] <;> rfl
def n2240 : Prim := .pair n114 n2239
theorem n2240_pure : n2240.noAsk=true := by simp only [n2240,Prim.noAsk,n114_pure,n2239_pure] <;> rfl
def n2241 : Prim := .comp n1 n2240
theorem n2241_pure : n2241.noAsk=true := by simp only [n2241,Prim.noAsk,n1_pure,n2240_pure] <;> rfl
def n2242 : Prim := .pair n1056 n2085
theorem n2242_pure : n2242.noAsk=true := by simp only [n2242,Prim.noAsk,n1056_pure,n2085_pure] <;> rfl
def n2243 : Prim := .pair n379 n2242
theorem n2243_pure : n2243.noAsk=true := by simp only [n2243,Prim.noAsk,n379_pure,n2242_pure] <;> rfl
def n2244 : Prim := .comp n1 n2243
theorem n2244_pure : n2244.noAsk=true := by simp only [n2244,Prim.noAsk,n1_pure,n2243_pure] <;> rfl
def n2245 : Prim := .pair n1080 n2244
theorem n2245_pure : n2245.noAsk=true := by simp only [n2245,Prim.noAsk,n1080_pure,n2244_pure] <;> rfl
def n2246 : Prim := .pair n379 n2245
theorem n2246_pure : n2246.noAsk=true := by simp only [n2246,Prim.noAsk,n379_pure,n2245_pure] <;> rfl
def n2247 : Prim := .comp n1 n2246
theorem n2247_pure : n2247.noAsk=true := by simp only [n2247,Prim.noAsk,n1_pure,n2246_pure] <;> rfl
def n2248 : Prim := .pair n1050 n2247
theorem n2248_pure : n2248.noAsk=true := by simp only [n2248,Prim.noAsk,n1050_pure,n2247_pure] <;> rfl
def n2249 : Prim := .pair n110 n2248
theorem n2249_pure : n2249.noAsk=true := by simp only [n2249,Prim.noAsk,n110_pure,n2248_pure] <;> rfl
def n2250 : Prim := .comp n1 n2249
theorem n2250_pure : n2250.noAsk=true := by simp only [n2250,Prim.noAsk,n1_pure,n2249_pure] <;> rfl
def n2251 : Prim := .pair n2241 n2250
theorem n2251_pure : n2251.noAsk=true := by simp only [n2251,Prim.noAsk,n2241_pure,n2250_pure] <;> rfl
def n2252 : Prim := .pair n379 n2251
theorem n2252_pure : n2252.noAsk=true := by simp only [n2252,Prim.noAsk,n379_pure,n2251_pure] <;> rfl
def n2253 : Prim := .comp n1 n2252
theorem n2253_pure : n2253.noAsk=true := by simp only [n2253,Prim.noAsk,n1_pure,n2252_pure] <;> rfl
def n2254 : Prim := .pair n2094 n2253
theorem n2254_pure : n2254.noAsk=true := by simp only [n2254,Prim.noAsk,n2094_pure,n2253_pure] <;> rfl
def n2255 : Prim := .pair n110 n2254
theorem n2255_pure : n2255.noAsk=true := by simp only [n2255,Prim.noAsk,n110_pure,n2254_pure] <;> rfl
def n2256 : Prim := .comp n1 n2255
theorem n2256_pure : n2256.noAsk=true := by simp only [n2256,Prim.noAsk,n1_pure,n2255_pure] <;> rfl
def n2257 : Prim := .pair n1065 n2256
theorem n2257_pure : n2257.noAsk=true := by simp only [n2257,Prim.noAsk,n1065_pure,n2256_pure] <;> rfl
def n2258 : Prim := .pair n379 n2257
theorem n2258_pure : n2258.noAsk=true := by simp only [n2258,Prim.noAsk,n379_pure,n2257_pure] <;> rfl
def n2259 : Prim := .comp n1 n2258
theorem n2259_pure : n2259.noAsk=true := by simp only [n2259,Prim.noAsk,n1_pure,n2258_pure] <;> rfl
def n2260 : Prim := .pair n2259 n1868
theorem n2260_pure : n2260.noAsk=true := by simp only [n2260,Prim.noAsk,n2259_pure,n1868_pure] <;> rfl
def n2261 : Prim := .pair n110 n2260
theorem n2261_pure : n2261.noAsk=true := by simp only [n2261,Prim.noAsk,n110_pure,n2260_pure] <;> rfl
def n2262 : Prim := .comp n1 n2261
theorem n2262_pure : n2262.noAsk=true := by simp only [n2262,Prim.noAsk,n1_pure,n2261_pure] <;> rfl
def n2263 : Prim := .pair n1041 n2262
theorem n2263_pure : n2263.noAsk=true := by simp only [n2263,Prim.noAsk,n1041_pure,n2262_pure] <;> rfl
def n2264 : Prim := .pair n110 n2263
theorem n2264_pure : n2264.noAsk=true := by simp only [n2264,Prim.noAsk,n110_pure,n2263_pure] <;> rfl
def n2265 : Prim := .comp n1 n2264
theorem n2265_pure : n2265.noAsk=true := by simp only [n2265,Prim.noAsk,n1_pure,n2264_pure] <;> rfl
def n2266 : Prim := .pair n2265 n1045
theorem n2266_pure : n2266.noAsk=true := by simp only [n2266,Prim.noAsk,n2265_pure,n1045_pure] <;> rfl
def n2267 : Prim := .pair n379 n2266
theorem n2267_pure : n2267.noAsk=true := by simp only [n2267,Prim.noAsk,n379_pure,n2266_pure] <;> rfl
def n2268 : Prim := .comp n1 n2267
theorem n2268_pure : n2268.noAsk=true := by simp only [n2268,Prim.noAsk,n1_pure,n2267_pure] <;> rfl
def n2269 : Prim := .pair n1038 n2268
theorem n2269_pure : n2269.noAsk=true := by simp only [n2269,Prim.noAsk,n1038_pure,n2268_pure] <;> rfl
def n2270 : Prim := .pair n114 n2269
theorem n2270_pure : n2270.noAsk=true := by simp only [n2270,Prim.noAsk,n114_pure,n2269_pure] <;> rfl
def n2271 : Prim := .comp n1 n2270
theorem n2271_pure : n2271.noAsk=true := by simp only [n2271,Prim.noAsk,n1_pure,n2270_pure] <;> rfl
def n2272 : Prim := .pair n1886 n1640
theorem n2272_pure : n2272.noAsk=true := by simp only [n2272,Prim.noAsk,n1886_pure,n1640_pure] <;> rfl
def n2273 : Prim := .pair n110 n2272
theorem n2273_pure : n2273.noAsk=true := by simp only [n2273,Prim.noAsk,n110_pure,n2272_pure] <;> rfl
def n2274 : Prim := .comp n1 n2273
theorem n2274_pure : n2274.noAsk=true := by simp only [n2274,Prim.noAsk,n1_pure,n2273_pure] <;> rfl
def n2275 : Prim := .pair n1368 n2274
theorem n2275_pure : n2275.noAsk=true := by simp only [n2275,Prim.noAsk,n1368_pure,n2274_pure] <;> rfl
def n2276 : Prim := .pair n379 n2275
theorem n2276_pure : n2276.noAsk=true := by simp only [n2276,Prim.noAsk,n379_pure,n2275_pure] <;> rfl
def n2277 : Prim := .comp n1 n2276
theorem n2277_pure : n2277.noAsk=true := by simp only [n2277,Prim.noAsk,n1_pure,n2276_pure] <;> rfl
def n2278 : Prim := .pair n1640 n1886
theorem n2278_pure : n2278.noAsk=true := by simp only [n2278,Prim.noAsk,n1640_pure,n1886_pure] <;> rfl
def n2279 : Prim := .pair n110 n2278
theorem n2279_pure : n2279.noAsk=true := by simp only [n2279,Prim.noAsk,n110_pure,n2278_pure] <;> rfl
def n2280 : Prim := .comp n1 n2279
theorem n2280_pure : n2280.noAsk=true := by simp only [n2280,Prim.noAsk,n1_pure,n2279_pure] <;> rfl
def n2281 : Prim := .pair n1368 n2280
theorem n2281_pure : n2281.noAsk=true := by simp only [n2281,Prim.noAsk,n1368_pure,n2280_pure] <;> rfl
def n2282 : Prim := .pair n379 n2281
theorem n2282_pure : n2282.noAsk=true := by simp only [n2282,Prim.noAsk,n379_pure,n2281_pure] <;> rfl
def n2283 : Prim := .comp n1 n2282
theorem n2283_pure : n2283.noAsk=true := by simp only [n2283,Prim.noAsk,n1_pure,n2282_pure] <;> rfl
def n2284 : Prim := .pair n2277 n2283
theorem n2284_pure : n2284.noAsk=true := by simp only [n2284,Prim.noAsk,n2277_pure,n2283_pure] <;> rfl
def n2285 : Prim := .pair n110 n2284
theorem n2285_pure : n2285.noAsk=true := by simp only [n2285,Prim.noAsk,n110_pure,n2284_pure] <;> rfl
def n2286 : Prim := .comp n1 n2285
theorem n2286_pure : n2286.noAsk=true := by simp only [n2286,Prim.noAsk,n1_pure,n2285_pure] <;> rfl
def n2287 : Prim := .pair n1065 n2286
theorem n2287_pure : n2287.noAsk=true := by simp only [n2287,Prim.noAsk,n1065_pure,n2286_pure] <;> rfl
def n2288 : Prim := .pair n379 n2287
theorem n2288_pure : n2288.noAsk=true := by simp only [n2288,Prim.noAsk,n379_pure,n2287_pure] <;> rfl
def n2289 : Prim := .comp n1 n2288
theorem n2289_pure : n2289.noAsk=true := by simp only [n2289,Prim.noAsk,n1_pure,n2288_pure] <;> rfl
def n2290 : Prim := .pair n1056 n2289
theorem n2290_pure : n2290.noAsk=true := by simp only [n2290,Prim.noAsk,n1056_pure,n2289_pure] <;> rfl
def n2291 : Prim := .pair n379 n2290
theorem n2291_pure : n2291.noAsk=true := by simp only [n2291,Prim.noAsk,n379_pure,n2290_pure] <;> rfl
def n2292 : Prim := .comp n1 n2291
theorem n2292_pure : n2292.noAsk=true := by simp only [n2292,Prim.noAsk,n1_pure,n2291_pure] <;> rfl
def n2293 : Prim := .pair n1080 n2292
theorem n2293_pure : n2293.noAsk=true := by simp only [n2293,Prim.noAsk,n1080_pure,n2292_pure] <;> rfl
def n2294 : Prim := .pair n379 n2293
theorem n2294_pure : n2294.noAsk=true := by simp only [n2294,Prim.noAsk,n379_pure,n2293_pure] <;> rfl
def n2295 : Prim := .comp n1 n2294
theorem n2295_pure : n2295.noAsk=true := by simp only [n2295,Prim.noAsk,n1_pure,n2294_pure] <;> rfl
def n2296 : Prim := .pair n1050 n2295
theorem n2296_pure : n2296.noAsk=true := by simp only [n2296,Prim.noAsk,n1050_pure,n2295_pure] <;> rfl
def n2297 : Prim := .pair n110 n2296
theorem n2297_pure : n2297.noAsk=true := by simp only [n2297,Prim.noAsk,n110_pure,n2296_pure] <;> rfl
def n2298 : Prim := .comp n1 n2297
theorem n2298_pure : n2298.noAsk=true := by simp only [n2298,Prim.noAsk,n1_pure,n2297_pure] <;> rfl
def n2299 : Prim := .pair n2271 n2298
theorem n2299_pure : n2299.noAsk=true := by simp only [n2299,Prim.noAsk,n2271_pure,n2298_pure] <;> rfl
def n2300 : Prim := .pair n379 n2299
theorem n2300_pure : n2300.noAsk=true := by simp only [n2300,Prim.noAsk,n379_pure,n2299_pure] <;> rfl
def n2301 : Prim := .comp n1 n2300
theorem n2301_pure : n2301.noAsk=true := by simp only [n2301,Prim.noAsk,n1_pure,n2300_pure] <;> rfl
def n2302 : Prim := .pair n1047 n1883
theorem n2302_pure : n2302.noAsk=true := by simp only [n2302,Prim.noAsk,n1047_pure,n1883_pure] <;> rfl
def n2303 : Prim := .pair n379 n2302
theorem n2303_pure : n2303.noAsk=true := by simp only [n2303,Prim.noAsk,n379_pure,n2302_pure] <;> rfl
def n2304 : Prim := .comp n1 n2303
theorem n2304_pure : n2304.noAsk=true := by simp only [n2304,Prim.noAsk,n1_pure,n2303_pure] <;> rfl
def n2305 : Prim := .pair n1045 n2304
theorem n2305_pure : n2305.noAsk=true := by simp only [n2305,Prim.noAsk,n1045_pure,n2304_pure] <;> rfl
def n2306 : Prim := .pair n379 n2305
theorem n2306_pure : n2306.noAsk=true := by simp only [n2306,Prim.noAsk,n379_pure,n2305_pure] <;> rfl
def n2307 : Prim := .comp n1 n2306
theorem n2307_pure : n2307.noAsk=true := by simp only [n2307,Prim.noAsk,n1_pure,n2306_pure] <;> rfl
def n2308 : Prim := .pair n1047 n2304
theorem n2308_pure : n2308.noAsk=true := by simp only [n2308,Prim.noAsk,n1047_pure,n2304_pure] <;> rfl
def n2309 : Prim := .pair n379 n2308
theorem n2309_pure : n2309.noAsk=true := by simp only [n2309,Prim.noAsk,n379_pure,n2308_pure] <;> rfl
def n2310 : Prim := .comp n1 n2309
theorem n2310_pure : n2310.noAsk=true := by simp only [n2310,Prim.noAsk,n1_pure,n2309_pure] <;> rfl
def n2311 : Prim := .pair n2310 n1919
theorem n2311_pure : n2311.noAsk=true := by simp only [n2311,Prim.noAsk,n2310_pure,n1919_pure] <;> rfl
def n2312 : Prim := .pair n110 n2311
theorem n2312_pure : n2312.noAsk=true := by simp only [n2312,Prim.noAsk,n110_pure,n2311_pure] <;> rfl
def n2313 : Prim := .comp n1 n2312
theorem n2313_pure : n2313.noAsk=true := by simp only [n2313,Prim.noAsk,n1_pure,n2312_pure] <;> rfl
def n2314 : Prim := .pair n1038 n2313
theorem n2314_pure : n2314.noAsk=true := by simp only [n2314,Prim.noAsk,n1038_pure,n2313_pure] <;> rfl
def n2315 : Prim := .pair n110 n2314
theorem n2315_pure : n2315.noAsk=true := by simp only [n2315,Prim.noAsk,n110_pure,n2314_pure] <;> rfl
def n2316 : Prim := .comp n1 n2315
theorem n2316_pure : n2316.noAsk=true := by simp only [n2316,Prim.noAsk,n1_pure,n2315_pure] <;> rfl
def n2317 : Prim := .pair n2316 n1865
theorem n2317_pure : n2317.noAsk=true := by simp only [n2317,Prim.noAsk,n2316_pure,n1865_pure] <;> rfl
def n2318 : Prim := .pair n110 n2317
theorem n2318_pure : n2318.noAsk=true := by simp only [n2318,Prim.noAsk,n110_pure,n2317_pure] <;> rfl
def n2319 : Prim := .comp n1 n2318
theorem n2319_pure : n2319.noAsk=true := by simp only [n2319,Prim.noAsk,n1_pure,n2318_pure] <;> rfl
def n2320 : Prim := .pair n1034 n2319
theorem n2320_pure : n2320.noAsk=true := by simp only [n2320,Prim.noAsk,n1034_pure,n2319_pure] <;> rfl
def n2321 : Prim := .pair n379 n2320
theorem n2321_pure : n2321.noAsk=true := by simp only [n2321,Prim.noAsk,n379_pure,n2320_pure] <;> rfl
def n2322 : Prim := .comp n1 n2321
theorem n2322_pure : n2322.noAsk=true := by simp only [n2322,Prim.noAsk,n1_pure,n2321_pure] <;> rfl
def n2323 : Prim := .pair n1919 n2322
theorem n2323_pure : n2323.noAsk=true := by simp only [n2323,Prim.noAsk,n1919_pure,n2322_pure] <;> rfl
def n2324 : Prim := .pair n110 n2323
theorem n2324_pure : n2324.noAsk=true := by simp only [n2324,Prim.noAsk,n110_pure,n2323_pure] <;> rfl
def n2325 : Prim := .comp n1 n2324
theorem n2325_pure : n2325.noAsk=true := by simp only [n2325,Prim.noAsk,n1_pure,n2324_pure] <;> rfl
def n2326 : Prim := .pair n2307 n2325
theorem n2326_pure : n2326.noAsk=true := by simp only [n2326,Prim.noAsk,n2307_pure,n2325_pure] <;> rfl
def n2327 : Prim := .pair n110 n2326
theorem n2327_pure : n2327.noAsk=true := by simp only [n2327,Prim.noAsk,n110_pure,n2326_pure] <;> rfl
def n2328 : Prim := .comp n1 n2327
theorem n2328_pure : n2328.noAsk=true := by simp only [n2328,Prim.noAsk,n1_pure,n2327_pure] <;> rfl
def n2329 : Prim := .pair n1038 n2328
theorem n2329_pure : n2329.noAsk=true := by simp only [n2329,Prim.noAsk,n1038_pure,n2328_pure] <;> rfl
def n2330 : Prim := .pair n110 n2329
theorem n2330_pure : n2330.noAsk=true := by simp only [n2330,Prim.noAsk,n110_pure,n2329_pure] <;> rfl
def n2331 : Prim := .comp n1 n2330
theorem n2331_pure : n2331.noAsk=true := by simp only [n2331,Prim.noAsk,n1_pure,n2330_pure] <;> rfl
def n2332 : Prim := .pair n2331 n1045
theorem n2332_pure : n2332.noAsk=true := by simp only [n2332,Prim.noAsk,n2331_pure,n1045_pure] <;> rfl
def n2333 : Prim := .pair n379 n2332
theorem n2333_pure : n2333.noAsk=true := by simp only [n2333,Prim.noAsk,n379_pure,n2332_pure] <;> rfl
def n2334 : Prim := .comp n1 n2333
theorem n2334_pure : n2334.noAsk=true := by simp only [n2334,Prim.noAsk,n1_pure,n2333_pure] <;> rfl
def n2335 : Prim := .pair n1038 n2334
theorem n2335_pure : n2335.noAsk=true := by simp only [n2335,Prim.noAsk,n1038_pure,n2334_pure] <;> rfl
def n2336 : Prim := .pair n114 n2335
theorem n2336_pure : n2336.noAsk=true := by simp only [n2336,Prim.noAsk,n114_pure,n2335_pure] <;> rfl
def n2337 : Prim := .comp n1 n2336
theorem n2337_pure : n2337.noAsk=true := by simp only [n2337,Prim.noAsk,n1_pure,n2336_pure] <;> rfl
def n2338 : Prim := .pair n1886 n1490
theorem n2338_pure : n2338.noAsk=true := by simp only [n2338,Prim.noAsk,n1886_pure,n1490_pure] <;> rfl
def n2339 : Prim := .pair n110 n2338
theorem n2339_pure : n2339.noAsk=true := by simp only [n2339,Prim.noAsk,n110_pure,n2338_pure] <;> rfl
def n2340 : Prim := .comp n1 n2339
theorem n2340_pure : n2340.noAsk=true := by simp only [n2340,Prim.noAsk,n1_pure,n2339_pure] <;> rfl
def n2341 : Prim := .pair n1368 n2340
theorem n2341_pure : n2341.noAsk=true := by simp only [n2341,Prim.noAsk,n1368_pure,n2340_pure] <;> rfl
def n2342 : Prim := .pair n379 n2341
theorem n2342_pure : n2342.noAsk=true := by simp only [n2342,Prim.noAsk,n379_pure,n2341_pure] <;> rfl
def n2343 : Prim := .comp n1 n2342
theorem n2343_pure : n2343.noAsk=true := by simp only [n2343,Prim.noAsk,n1_pure,n2342_pure] <;> rfl
def n2344 : Prim := .pair n1490 n1886
theorem n2344_pure : n2344.noAsk=true := by simp only [n2344,Prim.noAsk,n1490_pure,n1886_pure] <;> rfl
def n2345 : Prim := .pair n110 n2344
theorem n2345_pure : n2345.noAsk=true := by simp only [n2345,Prim.noAsk,n110_pure,n2344_pure] <;> rfl
def n2346 : Prim := .comp n1 n2345
theorem n2346_pure : n2346.noAsk=true := by simp only [n2346,Prim.noAsk,n1_pure,n2345_pure] <;> rfl
def n2347 : Prim := .pair n1368 n2346
theorem n2347_pure : n2347.noAsk=true := by simp only [n2347,Prim.noAsk,n1368_pure,n2346_pure] <;> rfl
def n2348 : Prim := .pair n379 n2347
theorem n2348_pure : n2348.noAsk=true := by simp only [n2348,Prim.noAsk,n379_pure,n2347_pure] <;> rfl
def n2349 : Prim := .comp n1 n2348
theorem n2349_pure : n2349.noAsk=true := by simp only [n2349,Prim.noAsk,n1_pure,n2348_pure] <;> rfl
def n2350 : Prim := .pair n2343 n2349
theorem n2350_pure : n2350.noAsk=true := by simp only [n2350,Prim.noAsk,n2343_pure,n2349_pure] <;> rfl
def n2351 : Prim := .pair n110 n2350
theorem n2351_pure : n2351.noAsk=true := by simp only [n2351,Prim.noAsk,n110_pure,n2350_pure] <;> rfl
def n2352 : Prim := .comp n1 n2351
theorem n2352_pure : n2352.noAsk=true := by simp only [n2352,Prim.noAsk,n1_pure,n2351_pure] <;> rfl
def n2353 : Prim := .pair n1065 n2352
theorem n2353_pure : n2353.noAsk=true := by simp only [n2353,Prim.noAsk,n1065_pure,n2352_pure] <;> rfl
def n2354 : Prim := .pair n379 n2353
theorem n2354_pure : n2354.noAsk=true := by simp only [n2354,Prim.noAsk,n379_pure,n2353_pure] <;> rfl
def n2355 : Prim := .comp n1 n2354
theorem n2355_pure : n2355.noAsk=true := by simp only [n2355,Prim.noAsk,n1_pure,n2354_pure] <;> rfl
def n2356 : Prim := .pair n1056 n2355
theorem n2356_pure : n2356.noAsk=true := by simp only [n2356,Prim.noAsk,n1056_pure,n2355_pure] <;> rfl
def n2357 : Prim := .pair n379 n2356
theorem n2357_pure : n2357.noAsk=true := by simp only [n2357,Prim.noAsk,n379_pure,n2356_pure] <;> rfl
def n2358 : Prim := .comp n1 n2357
theorem n2358_pure : n2358.noAsk=true := by simp only [n2358,Prim.noAsk,n1_pure,n2357_pure] <;> rfl
def n2359 : Prim := .pair n1080 n2358
theorem n2359_pure : n2359.noAsk=true := by simp only [n2359,Prim.noAsk,n1080_pure,n2358_pure] <;> rfl
def n2360 : Prim := .pair n379 n2359
theorem n2360_pure : n2360.noAsk=true := by simp only [n2360,Prim.noAsk,n379_pure,n2359_pure] <;> rfl
def n2361 : Prim := .comp n1 n2360
theorem n2361_pure : n2361.noAsk=true := by simp only [n2361,Prim.noAsk,n1_pure,n2360_pure] <;> rfl
def n2362 : Prim := .pair n1050 n2361
theorem n2362_pure : n2362.noAsk=true := by simp only [n2362,Prim.noAsk,n1050_pure,n2361_pure] <;> rfl
def n2363 : Prim := .pair n110 n2362
theorem n2363_pure : n2363.noAsk=true := by simp only [n2363,Prim.noAsk,n110_pure,n2362_pure] <;> rfl
def n2364 : Prim := .comp n1 n2363
theorem n2364_pure : n2364.noAsk=true := by simp only [n2364,Prim.noAsk,n1_pure,n2363_pure] <;> rfl
def n2365 : Prim := .pair n2337 n2364
theorem n2365_pure : n2365.noAsk=true := by simp only [n2365,Prim.noAsk,n2337_pure,n2364_pure] <;> rfl
def n2366 : Prim := .pair n379 n2365
theorem n2366_pure : n2366.noAsk=true := by simp only [n2366,Prim.noAsk,n379_pure,n2365_pure] <;> rfl
def n2367 : Prim := .comp n1 n2366
theorem n2367_pure : n2367.noAsk=true := by simp only [n2367,Prim.noAsk,n1_pure,n2366_pure] <;> rfl
def n2368 : Prim := .pair n1370 n2307
theorem n2368_pure : n2368.noAsk=true := by simp only [n2368,Prim.noAsk,n1370_pure,n2307_pure] <;> rfl
def n2369 : Prim := .pair n110 n2368
theorem n2369_pure : n2369.noAsk=true := by simp only [n2369,Prim.noAsk,n110_pure,n2368_pure] <;> rfl
def n2370 : Prim := .comp n1 n2369
theorem n2370_pure : n2370.noAsk=true := by simp only [n2370,Prim.noAsk,n1_pure,n2369_pure] <;> rfl
def n2371 : Prim := .pair n2370 n1865
theorem n2371_pure : n2371.noAsk=true := by simp only [n2371,Prim.noAsk,n2370_pure,n1865_pure] <;> rfl
def n2372 : Prim := .pair n110 n2371
theorem n2372_pure : n2372.noAsk=true := by simp only [n2372,Prim.noAsk,n110_pure,n2371_pure] <;> rfl
def n2373 : Prim := .comp n1 n2372
theorem n2373_pure : n2373.noAsk=true := by simp only [n2373,Prim.noAsk,n1_pure,n2372_pure] <;> rfl
def n2374 : Prim := .pair n1034 n2373
theorem n2374_pure : n2374.noAsk=true := by simp only [n2374,Prim.noAsk,n1034_pure,n2373_pure] <;> rfl
def n2375 : Prim := .pair n379 n2374
theorem n2375_pure : n2375.noAsk=true := by simp only [n2375,Prim.noAsk,n379_pure,n2374_pure] <;> rfl
def n2376 : Prim := .comp n1 n2375
theorem n2376_pure : n2376.noAsk=true := by simp only [n2376,Prim.noAsk,n1_pure,n2375_pure] <;> rfl
def n2377 : Prim := .pair n1919 n2376
theorem n2377_pure : n2377.noAsk=true := by simp only [n2377,Prim.noAsk,n1919_pure,n2376_pure] <;> rfl
def n2378 : Prim := .pair n110 n2377
theorem n2378_pure : n2378.noAsk=true := by simp only [n2378,Prim.noAsk,n110_pure,n2377_pure] <;> rfl
def n2379 : Prim := .comp n1 n2378
theorem n2379_pure : n2379.noAsk=true := by simp only [n2379,Prim.noAsk,n1_pure,n2378_pure] <;> rfl
def n2380 : Prim := .pair n2310 n2379
theorem n2380_pure : n2380.noAsk=true := by simp only [n2380,Prim.noAsk,n2310_pure,n2379_pure] <;> rfl
def n2381 : Prim := .pair n110 n2380
theorem n2381_pure : n2381.noAsk=true := by simp only [n2381,Prim.noAsk,n110_pure,n2380_pure] <;> rfl
def n2382 : Prim := .comp n1 n2381
theorem n2382_pure : n2382.noAsk=true := by simp only [n2382,Prim.noAsk,n1_pure,n2381_pure] <;> rfl
def n2383 : Prim := .pair n1038 n2382
theorem n2383_pure : n2383.noAsk=true := by simp only [n2383,Prim.noAsk,n1038_pure,n2382_pure] <;> rfl
def n2384 : Prim := .pair n110 n2383
theorem n2384_pure : n2384.noAsk=true := by simp only [n2384,Prim.noAsk,n110_pure,n2383_pure] <;> rfl
def n2385 : Prim := .comp n1 n2384
theorem n2385_pure : n2385.noAsk=true := by simp only [n2385,Prim.noAsk,n1_pure,n2384_pure] <;> rfl
def n2386 : Prim := .pair n2385 n1045
theorem n2386_pure : n2386.noAsk=true := by simp only [n2386,Prim.noAsk,n2385_pure,n1045_pure] <;> rfl
def n2387 : Prim := .pair n379 n2386
theorem n2387_pure : n2387.noAsk=true := by simp only [n2387,Prim.noAsk,n379_pure,n2386_pure] <;> rfl
def n2388 : Prim := .comp n1 n2387
theorem n2388_pure : n2388.noAsk=true := by simp only [n2388,Prim.noAsk,n1_pure,n2387_pure] <;> rfl
def n2389 : Prim := .pair n1038 n2388
theorem n2389_pure : n2389.noAsk=true := by simp only [n2389,Prim.noAsk,n1038_pure,n2388_pure] <;> rfl
def n2390 : Prim := .pair n114 n2389
theorem n2390_pure : n2390.noAsk=true := by simp only [n2390,Prim.noAsk,n114_pure,n2389_pure] <;> rfl
def n2391 : Prim := .comp n1 n2390
theorem n2391_pure : n2391.noAsk=true := by simp only [n2391,Prim.noAsk,n1_pure,n2390_pure] <;> rfl
def n2392 : Prim := .pair n1370 n1038
theorem n2392_pure : n2392.noAsk=true := by simp only [n2392,Prim.noAsk,n1370_pure,n1038_pure] <;> rfl
def n2393 : Prim := .pair n110 n2392
theorem n2393_pure : n2393.noAsk=true := by simp only [n2393,Prim.noAsk,n110_pure,n2392_pure] <;> rfl
def n2394 : Prim := .comp n1 n2393
theorem n2394_pure : n2394.noAsk=true := by simp only [n2394,Prim.noAsk,n1_pure,n2393_pure] <;> rfl
def n2395 : Prim := .pair n1886 n2394
theorem n2395_pure : n2395.noAsk=true := by simp only [n2395,Prim.noAsk,n1886_pure,n2394_pure] <;> rfl
def n2396 : Prim := .pair n110 n2395
theorem n2396_pure : n2396.noAsk=true := by simp only [n2396,Prim.noAsk,n110_pure,n2395_pure] <;> rfl
def n2397 : Prim := .comp n1 n2396
theorem n2397_pure : n2397.noAsk=true := by simp only [n2397,Prim.noAsk,n1_pure,n2396_pure] <;> rfl
def n2398 : Prim := .pair n1368 n2397
theorem n2398_pure : n2398.noAsk=true := by simp only [n2398,Prim.noAsk,n1368_pure,n2397_pure] <;> rfl
def n2399 : Prim := .pair n379 n2398
theorem n2399_pure : n2399.noAsk=true := by simp only [n2399,Prim.noAsk,n379_pure,n2398_pure] <;> rfl
def n2400 : Prim := .comp n1 n2399
theorem n2400_pure : n2400.noAsk=true := by simp only [n2400,Prim.noAsk,n1_pure,n2399_pure] <;> rfl
def n2401 : Prim := .pair n2394 n1886
theorem n2401_pure : n2401.noAsk=true := by simp only [n2401,Prim.noAsk,n2394_pure,n1886_pure] <;> rfl
def n2402 : Prim := .pair n110 n2401
theorem n2402_pure : n2402.noAsk=true := by simp only [n2402,Prim.noAsk,n110_pure,n2401_pure] <;> rfl
def n2403 : Prim := .comp n1 n2402
theorem n2403_pure : n2403.noAsk=true := by simp only [n2403,Prim.noAsk,n1_pure,n2402_pure] <;> rfl
def n2404 : Prim := .pair n1368 n2403
theorem n2404_pure : n2404.noAsk=true := by simp only [n2404,Prim.noAsk,n1368_pure,n2403_pure] <;> rfl
def n2405 : Prim := .pair n379 n2404
theorem n2405_pure : n2405.noAsk=true := by simp only [n2405,Prim.noAsk,n379_pure,n2404_pure] <;> rfl
def n2406 : Prim := .comp n1 n2405
theorem n2406_pure : n2406.noAsk=true := by simp only [n2406,Prim.noAsk,n1_pure,n2405_pure] <;> rfl
def n2407 : Prim := .pair n2400 n2406
theorem n2407_pure : n2407.noAsk=true := by simp only [n2407,Prim.noAsk,n2400_pure,n2406_pure] <;> rfl
def n2408 : Prim := .pair n110 n2407
theorem n2408_pure : n2408.noAsk=true := by simp only [n2408,Prim.noAsk,n110_pure,n2407_pure] <;> rfl
def n2409 : Prim := .comp n1 n2408
theorem n2409_pure : n2409.noAsk=true := by simp only [n2409,Prim.noAsk,n1_pure,n2408_pure] <;> rfl
def n2410 : Prim := .pair n1065 n2409
theorem n2410_pure : n2410.noAsk=true := by simp only [n2410,Prim.noAsk,n1065_pure,n2409_pure] <;> rfl
def n2411 : Prim := .pair n379 n2410
theorem n2411_pure : n2411.noAsk=true := by simp only [n2411,Prim.noAsk,n379_pure,n2410_pure] <;> rfl
def n2412 : Prim := .comp n1 n2411
theorem n2412_pure : n2412.noAsk=true := by simp only [n2412,Prim.noAsk,n1_pure,n2411_pure] <;> rfl
def n2413 : Prim := .pair n1056 n2412
theorem n2413_pure : n2413.noAsk=true := by simp only [n2413,Prim.noAsk,n1056_pure,n2412_pure] <;> rfl
def n2414 : Prim := .pair n379 n2413
theorem n2414_pure : n2414.noAsk=true := by simp only [n2414,Prim.noAsk,n379_pure,n2413_pure] <;> rfl
def n2415 : Prim := .comp n1 n2414
theorem n2415_pure : n2415.noAsk=true := by simp only [n2415,Prim.noAsk,n1_pure,n2414_pure] <;> rfl
def n2416 : Prim := .pair n1080 n2415
theorem n2416_pure : n2416.noAsk=true := by simp only [n2416,Prim.noAsk,n1080_pure,n2415_pure] <;> rfl
def n2417 : Prim := .pair n379 n2416
theorem n2417_pure : n2417.noAsk=true := by simp only [n2417,Prim.noAsk,n379_pure,n2416_pure] <;> rfl
def n2418 : Prim := .comp n1 n2417
theorem n2418_pure : n2418.noAsk=true := by simp only [n2418,Prim.noAsk,n1_pure,n2417_pure] <;> rfl
def n2419 : Prim := .pair n1050 n2418
theorem n2419_pure : n2419.noAsk=true := by simp only [n2419,Prim.noAsk,n1050_pure,n2418_pure] <;> rfl
def n2420 : Prim := .pair n110 n2419
theorem n2420_pure : n2420.noAsk=true := by simp only [n2420,Prim.noAsk,n110_pure,n2419_pure] <;> rfl
def n2421 : Prim := .comp n1 n2420
theorem n2421_pure : n2421.noAsk=true := by simp only [n2421,Prim.noAsk,n1_pure,n2420_pure] <;> rfl
def n2422 : Prim := .pair n2391 n2421
theorem n2422_pure : n2422.noAsk=true := by simp only [n2422,Prim.noAsk,n2391_pure,n2421_pure] <;> rfl
def n2423 : Prim := .pair n379 n2422
theorem n2423_pure : n2423.noAsk=true := by simp only [n2423,Prim.noAsk,n379_pure,n2422_pure] <;> rfl
def n2424 : Prim := .comp n1 n2423
theorem n2424_pure : n2424.noAsk=true := by simp only [n2424,Prim.noAsk,n1_pure,n2423_pure] <;> rfl
def n2425 : Prim := .pair n2012 n1038
theorem n2425_pure : n2425.noAsk=true := by simp only [n2425,Prim.noAsk,n2012_pure,n1038_pure] <;> rfl
def n2426 : Prim := .pair n110 n2425
theorem n2426_pure : n2426.noAsk=true := by simp only [n2426,Prim.noAsk,n110_pure,n2425_pure] <;> rfl
def n2427 : Prim := .comp n1 n2426
theorem n2427_pure : n2427.noAsk=true := by simp only [n2427,Prim.noAsk,n1_pure,n2426_pure] <;> rfl
def n2428 : Prim := .pair n1967 n2427
theorem n2428_pure : n2428.noAsk=true := by simp only [n2428,Prim.noAsk,n1967_pure,n2427_pure] <;> rfl
def n2429 : Prim := .pair n110 n2428
theorem n2429_pure : n2429.noAsk=true := by simp only [n2429,Prim.noAsk,n110_pure,n2428_pure] <;> rfl
def n2430 : Prim := .comp n1 n2429
theorem n2430_pure : n2430.noAsk=true := by simp only [n2430,Prim.noAsk,n1_pure,n2429_pure] <;> rfl
def n2431 : Prim := .pair n2310 n2430
theorem n2431_pure : n2431.noAsk=true := by simp only [n2431,Prim.noAsk,n2310_pure,n2430_pure] <;> rfl
def n2432 : Prim := .pair n110 n2431
theorem n2432_pure : n2432.noAsk=true := by simp only [n2432,Prim.noAsk,n110_pure,n2431_pure] <;> rfl
def n2433 : Prim := .comp n1 n2432
theorem n2433_pure : n2433.noAsk=true := by simp only [n2433,Prim.noAsk,n1_pure,n2432_pure] <;> rfl
def n2434 : Prim := .pair n1829 n2433
theorem n2434_pure : n2434.noAsk=true := by simp only [n2434,Prim.noAsk,n1829_pure,n2433_pure] <;> rfl
def n2435 : Prim := .pair n110 n2434
theorem n2435_pure : n2435.noAsk=true := by simp only [n2435,Prim.noAsk,n110_pure,n2434_pure] <;> rfl
def n2436 : Prim := .comp n1 n2435
theorem n2436_pure : n2436.noAsk=true := by simp only [n2436,Prim.noAsk,n1_pure,n2435_pure] <;> rfl
def n2437 : Prim := .pair n2436 n1865
theorem n2437_pure : n2437.noAsk=true := by simp only [n2437,Prim.noAsk,n2436_pure,n1865_pure] <;> rfl
def n2438 : Prim := .pair n110 n2437
theorem n2438_pure : n2438.noAsk=true := by simp only [n2438,Prim.noAsk,n110_pure,n2437_pure] <;> rfl
def n2439 : Prim := .comp n1 n2438
theorem n2439_pure : n2439.noAsk=true := by simp only [n2439,Prim.noAsk,n1_pure,n2438_pure] <;> rfl
def n2440 : Prim := .pair n1034 n2439
theorem n2440_pure : n2440.noAsk=true := by simp only [n2440,Prim.noAsk,n1034_pure,n2439_pure] <;> rfl
def n2441 : Prim := .pair n379 n2440
theorem n2441_pure : n2441.noAsk=true := by simp only [n2441,Prim.noAsk,n379_pure,n2440_pure] <;> rfl
def n2442 : Prim := .comp n1 n2441
theorem n2442_pure : n2442.noAsk=true := by simp only [n2442,Prim.noAsk,n1_pure,n2441_pure] <;> rfl
def n2443 : Prim := .pair n1967 n2442
theorem n2443_pure : n2443.noAsk=true := by simp only [n2443,Prim.noAsk,n1967_pure,n2442_pure] <;> rfl
def n2444 : Prim := .pair n110 n2443
theorem n2444_pure : n2444.noAsk=true := by simp only [n2444,Prim.noAsk,n110_pure,n2443_pure] <;> rfl
def n2445 : Prim := .comp n1 n2444
theorem n2445_pure : n2445.noAsk=true := by simp only [n2445,Prim.noAsk,n1_pure,n2444_pure] <;> rfl
def n2446 : Prim := .pair n2307 n2445
theorem n2446_pure : n2446.noAsk=true := by simp only [n2446,Prim.noAsk,n2307_pure,n2445_pure] <;> rfl
def n2447 : Prim := .pair n110 n2446
theorem n2447_pure : n2447.noAsk=true := by simp only [n2447,Prim.noAsk,n110_pure,n2446_pure] <;> rfl
def n2448 : Prim := .comp n1 n2447
theorem n2448_pure : n2448.noAsk=true := by simp only [n2448,Prim.noAsk,n1_pure,n2447_pure] <;> rfl
def n2449 : Prim := .pair n1038 n2448
theorem n2449_pure : n2449.noAsk=true := by simp only [n2449,Prim.noAsk,n1038_pure,n2448_pure] <;> rfl
def n2450 : Prim := .pair n110 n2449
theorem n2450_pure : n2450.noAsk=true := by simp only [n2450,Prim.noAsk,n110_pure,n2449_pure] <;> rfl
def n2451 : Prim := .comp n1 n2450
theorem n2451_pure : n2451.noAsk=true := by simp only [n2451,Prim.noAsk,n1_pure,n2450_pure] <;> rfl
def n2452 : Prim := .pair n2451 n1045
theorem n2452_pure : n2452.noAsk=true := by simp only [n2452,Prim.noAsk,n2451_pure,n1045_pure] <;> rfl
def n2453 : Prim := .pair n379 n2452
theorem n2453_pure : n2453.noAsk=true := by simp only [n2453,Prim.noAsk,n379_pure,n2452_pure] <;> rfl
def n2454 : Prim := .comp n1 n2453
theorem n2454_pure : n2454.noAsk=true := by simp only [n2454,Prim.noAsk,n1_pure,n2453_pure] <;> rfl
def n2455 : Prim := .pair n1038 n2454
theorem n2455_pure : n2455.noAsk=true := by simp only [n2455,Prim.noAsk,n1038_pure,n2454_pure] <;> rfl
def n2456 : Prim := .pair n114 n2455
theorem n2456_pure : n2456.noAsk=true := by simp only [n2456,Prim.noAsk,n114_pure,n2455_pure] <;> rfl
def n2457 : Prim := .comp n1 n2456
theorem n2457_pure : n2457.noAsk=true := by simp only [n2457,Prim.noAsk,n1_pure,n2456_pure] <;> rfl
def n2458 : Prim := .pair n1886 n1508
theorem n2458_pure : n2458.noAsk=true := by simp only [n2458,Prim.noAsk,n1886_pure,n1508_pure] <;> rfl
def n2459 : Prim := .pair n110 n2458
theorem n2459_pure : n2459.noAsk=true := by simp only [n2459,Prim.noAsk,n110_pure,n2458_pure] <;> rfl
def n2460 : Prim := .comp n1 n2459
theorem n2460_pure : n2460.noAsk=true := by simp only [n2460,Prim.noAsk,n1_pure,n2459_pure] <;> rfl
def n2461 : Prim := .pair n1368 n2460
theorem n2461_pure : n2461.noAsk=true := by simp only [n2461,Prim.noAsk,n1368_pure,n2460_pure] <;> rfl
def n2462 : Prim := .pair n379 n2461
theorem n2462_pure : n2462.noAsk=true := by simp only [n2462,Prim.noAsk,n379_pure,n2461_pure] <;> rfl
def n2463 : Prim := .comp n1 n2462
theorem n2463_pure : n2463.noAsk=true := by simp only [n2463,Prim.noAsk,n1_pure,n2462_pure] <;> rfl
def n2464 : Prim := .pair n1508 n1886
theorem n2464_pure : n2464.noAsk=true := by simp only [n2464,Prim.noAsk,n1508_pure,n1886_pure] <;> rfl
def n2465 : Prim := .pair n110 n2464
theorem n2465_pure : n2465.noAsk=true := by simp only [n2465,Prim.noAsk,n110_pure,n2464_pure] <;> rfl
def n2466 : Prim := .comp n1 n2465
theorem n2466_pure : n2466.noAsk=true := by simp only [n2466,Prim.noAsk,n1_pure,n2465_pure] <;> rfl
def n2467 : Prim := .pair n1368 n2466
theorem n2467_pure : n2467.noAsk=true := by simp only [n2467,Prim.noAsk,n1368_pure,n2466_pure] <;> rfl
def n2468 : Prim := .pair n379 n2467
theorem n2468_pure : n2468.noAsk=true := by simp only [n2468,Prim.noAsk,n379_pure,n2467_pure] <;> rfl
def n2469 : Prim := .comp n1 n2468
theorem n2469_pure : n2469.noAsk=true := by simp only [n2469,Prim.noAsk,n1_pure,n2468_pure] <;> rfl
def n2470 : Prim := .pair n2463 n2469
theorem n2470_pure : n2470.noAsk=true := by simp only [n2470,Prim.noAsk,n2463_pure,n2469_pure] <;> rfl
def n2471 : Prim := .pair n110 n2470
theorem n2471_pure : n2471.noAsk=true := by simp only [n2471,Prim.noAsk,n110_pure,n2470_pure] <;> rfl
def n2472 : Prim := .comp n1 n2471
theorem n2472_pure : n2472.noAsk=true := by simp only [n2472,Prim.noAsk,n1_pure,n2471_pure] <;> rfl
def n2473 : Prim := .pair n1065 n2472
theorem n2473_pure : n2473.noAsk=true := by simp only [n2473,Prim.noAsk,n1065_pure,n2472_pure] <;> rfl
def n2474 : Prim := .pair n379 n2473
theorem n2474_pure : n2474.noAsk=true := by simp only [n2474,Prim.noAsk,n379_pure,n2473_pure] <;> rfl
def n2475 : Prim := .comp n1 n2474
theorem n2475_pure : n2475.noAsk=true := by simp only [n2475,Prim.noAsk,n1_pure,n2474_pure] <;> rfl
def n2476 : Prim := .pair n1056 n2475
theorem n2476_pure : n2476.noAsk=true := by simp only [n2476,Prim.noAsk,n1056_pure,n2475_pure] <;> rfl
def n2477 : Prim := .pair n379 n2476
theorem n2477_pure : n2477.noAsk=true := by simp only [n2477,Prim.noAsk,n379_pure,n2476_pure] <;> rfl
def n2478 : Prim := .comp n1 n2477
theorem n2478_pure : n2478.noAsk=true := by simp only [n2478,Prim.noAsk,n1_pure,n2477_pure] <;> rfl
def n2479 : Prim := .pair n1080 n2478
theorem n2479_pure : n2479.noAsk=true := by simp only [n2479,Prim.noAsk,n1080_pure,n2478_pure] <;> rfl
def n2480 : Prim := .pair n379 n2479
theorem n2480_pure : n2480.noAsk=true := by simp only [n2480,Prim.noAsk,n379_pure,n2479_pure] <;> rfl
def n2481 : Prim := .comp n1 n2480
theorem n2481_pure : n2481.noAsk=true := by simp only [n2481,Prim.noAsk,n1_pure,n2480_pure] <;> rfl
def n2482 : Prim := .pair n1050 n2481
theorem n2482_pure : n2482.noAsk=true := by simp only [n2482,Prim.noAsk,n1050_pure,n2481_pure] <;> rfl
def n2483 : Prim := .pair n110 n2482
theorem n2483_pure : n2483.noAsk=true := by simp only [n2483,Prim.noAsk,n110_pure,n2482_pure] <;> rfl
def n2484 : Prim := .comp n1 n2483
theorem n2484_pure : n2484.noAsk=true := by simp only [n2484,Prim.noAsk,n1_pure,n2483_pure] <;> rfl
def n2485 : Prim := .pair n2457 n2484
theorem n2485_pure : n2485.noAsk=true := by simp only [n2485,Prim.noAsk,n2457_pure,n2484_pure] <;> rfl
def n2486 : Prim := .pair n379 n2485
theorem n2486_pure : n2486.noAsk=true := by simp only [n2486,Prim.noAsk,n379_pure,n2485_pure] <;> rfl
def n2487 : Prim := .comp n1 n2486
theorem n2487_pure : n2487.noAsk=true := by simp only [n2487,Prim.noAsk,n1_pure,n2486_pure] <;> rfl
def n2488 : Prim := .pair n1919 n1038
theorem n2488_pure : n2488.noAsk=true := by simp only [n2488,Prim.noAsk,n1919_pure,n1038_pure] <;> rfl
def n2489 : Prim := .pair n110 n2488
theorem n2489_pure : n2489.noAsk=true := by simp only [n2489,Prim.noAsk,n110_pure,n2488_pure] <;> rfl
def n2490 : Prim := .comp n1 n2489
theorem n2490_pure : n2490.noAsk=true := by simp only [n2490,Prim.noAsk,n1_pure,n2489_pure] <;> rfl
def n2491 : Prim := .pair n2304 n2490
theorem n2491_pure : n2491.noAsk=true := by simp only [n2491,Prim.noAsk,n2304_pure,n2490_pure] <;> rfl
def n2492 : Prim := .pair n110 n2491
theorem n2492_pure : n2492.noAsk=true := by simp only [n2492,Prim.noAsk,n110_pure,n2491_pure] <;> rfl
def n2493 : Prim := .comp n1 n2492
theorem n2493_pure : n2493.noAsk=true := by simp only [n2493,Prim.noAsk,n1_pure,n2492_pure] <;> rfl
def n2494 : Prim := .pair n1640 n2493
theorem n2494_pure : n2494.noAsk=true := by simp only [n2494,Prim.noAsk,n1640_pure,n2493_pure] <;> rfl
def n2495 : Prim := .pair n110 n2494
theorem n2495_pure : n2495.noAsk=true := by simp only [n2495,Prim.noAsk,n110_pure,n2494_pure] <;> rfl
def n2496 : Prim := .comp n1 n2495
theorem n2496_pure : n2496.noAsk=true := by simp only [n2496,Prim.noAsk,n1_pure,n2495_pure] <;> rfl
def n2497 : Prim := .pair n2496 n1865
theorem n2497_pure : n2497.noAsk=true := by simp only [n2497,Prim.noAsk,n2496_pure,n1865_pure] <;> rfl
def n2498 : Prim := .pair n110 n2497
theorem n2498_pure : n2498.noAsk=true := by simp only [n2498,Prim.noAsk,n110_pure,n2497_pure] <;> rfl
def n2499 : Prim := .comp n1 n2498
theorem n2499_pure : n2499.noAsk=true := by simp only [n2499,Prim.noAsk,n1_pure,n2498_pure] <;> rfl
def n2500 : Prim := .pair n1034 n2499
theorem n2500_pure : n2500.noAsk=true := by simp only [n2500,Prim.noAsk,n1034_pure,n2499_pure] <;> rfl
def n2501 : Prim := .pair n379 n2500
theorem n2501_pure : n2501.noAsk=true := by simp only [n2501,Prim.noAsk,n379_pure,n2500_pure] <;> rfl
def n2502 : Prim := .comp n1 n2501
theorem n2502_pure : n2502.noAsk=true := by simp only [n2502,Prim.noAsk,n1_pure,n2501_pure] <;> rfl
def n2503 : Prim := .pair n2490 n2502
theorem n2503_pure : n2503.noAsk=true := by simp only [n2503,Prim.noAsk,n2490_pure,n2502_pure] <;> rfl
def n2504 : Prim := .pair n110 n2503
theorem n2504_pure : n2504.noAsk=true := by simp only [n2504,Prim.noAsk,n110_pure,n2503_pure] <;> rfl
def n2505 : Prim := .comp n1 n2504
theorem n2505_pure : n2505.noAsk=true := by simp only [n2505,Prim.noAsk,n1_pure,n2504_pure] <;> rfl
def n2506 : Prim := .pair n2304 n2505
theorem n2506_pure : n2506.noAsk=true := by simp only [n2506,Prim.noAsk,n2304_pure,n2505_pure] <;> rfl
def n2507 : Prim := .pair n110 n2506
theorem n2507_pure : n2507.noAsk=true := by simp only [n2507,Prim.noAsk,n110_pure,n2506_pure] <;> rfl
def n2508 : Prim := .comp n1 n2507
theorem n2508_pure : n2508.noAsk=true := by simp only [n2508,Prim.noAsk,n1_pure,n2507_pure] <;> rfl
def n2509 : Prim := .pair n1038 n2508
theorem n2509_pure : n2509.noAsk=true := by simp only [n2509,Prim.noAsk,n1038_pure,n2508_pure] <;> rfl
def n2510 : Prim := .pair n110 n2509
theorem n2510_pure : n2510.noAsk=true := by simp only [n2510,Prim.noAsk,n110_pure,n2509_pure] <;> rfl
def n2511 : Prim := .comp n1 n2510
theorem n2511_pure : n2511.noAsk=true := by simp only [n2511,Prim.noAsk,n1_pure,n2510_pure] <;> rfl
def n2512 : Prim := .pair n2511 n1045
theorem n2512_pure : n2512.noAsk=true := by simp only [n2512,Prim.noAsk,n2511_pure,n1045_pure] <;> rfl
def n2513 : Prim := .pair n379 n2512
theorem n2513_pure : n2513.noAsk=true := by simp only [n2513,Prim.noAsk,n379_pure,n2512_pure] <;> rfl
def n2514 : Prim := .comp n1 n2513
theorem n2514_pure : n2514.noAsk=true := by simp only [n2514,Prim.noAsk,n1_pure,n2513_pure] <;> rfl
def n2515 : Prim := .pair n1038 n2514
theorem n2515_pure : n2515.noAsk=true := by simp only [n2515,Prim.noAsk,n1038_pure,n2514_pure] <;> rfl
def n2516 : Prim := .pair n114 n2515
theorem n2516_pure : n2516.noAsk=true := by simp only [n2516,Prim.noAsk,n114_pure,n2515_pure] <;> rfl
def n2517 : Prim := .comp n1 n2516
theorem n2517_pure : n2517.noAsk=true := by simp only [n2517,Prim.noAsk,n1_pure,n2516_pure] <;> rfl
def n2518 : Prim := .pair n1886 n1550
theorem n2518_pure : n2518.noAsk=true := by simp only [n2518,Prim.noAsk,n1886_pure,n1550_pure] <;> rfl
def n2519 : Prim := .pair n110 n2518
theorem n2519_pure : n2519.noAsk=true := by simp only [n2519,Prim.noAsk,n110_pure,n2518_pure] <;> rfl
def n2520 : Prim := .comp n1 n2519
theorem n2520_pure : n2520.noAsk=true := by simp only [n2520,Prim.noAsk,n1_pure,n2519_pure] <;> rfl
def n2521 : Prim := .pair n1368 n2520
theorem n2521_pure : n2521.noAsk=true := by simp only [n2521,Prim.noAsk,n1368_pure,n2520_pure] <;> rfl
def n2522 : Prim := .pair n379 n2521
theorem n2522_pure : n2522.noAsk=true := by simp only [n2522,Prim.noAsk,n379_pure,n2521_pure] <;> rfl
def n2523 : Prim := .comp n1 n2522
theorem n2523_pure : n2523.noAsk=true := by simp only [n2523,Prim.noAsk,n1_pure,n2522_pure] <;> rfl
def n2524 : Prim := .pair n1550 n1886
theorem n2524_pure : n2524.noAsk=true := by simp only [n2524,Prim.noAsk,n1550_pure,n1886_pure] <;> rfl
def n2525 : Prim := .pair n110 n2524
theorem n2525_pure : n2525.noAsk=true := by simp only [n2525,Prim.noAsk,n110_pure,n2524_pure] <;> rfl
def n2526 : Prim := .comp n1 n2525
theorem n2526_pure : n2526.noAsk=true := by simp only [n2526,Prim.noAsk,n1_pure,n2525_pure] <;> rfl
def n2527 : Prim := .pair n1368 n2526
theorem n2527_pure : n2527.noAsk=true := by simp only [n2527,Prim.noAsk,n1368_pure,n2526_pure] <;> rfl
def n2528 : Prim := .pair n379 n2527
theorem n2528_pure : n2528.noAsk=true := by simp only [n2528,Prim.noAsk,n379_pure,n2527_pure] <;> rfl
def n2529 : Prim := .comp n1 n2528
theorem n2529_pure : n2529.noAsk=true := by simp only [n2529,Prim.noAsk,n1_pure,n2528_pure] <;> rfl
def n2530 : Prim := .pair n2523 n2529
theorem n2530_pure : n2530.noAsk=true := by simp only [n2530,Prim.noAsk,n2523_pure,n2529_pure] <;> rfl
def n2531 : Prim := .pair n110 n2530
theorem n2531_pure : n2531.noAsk=true := by simp only [n2531,Prim.noAsk,n110_pure,n2530_pure] <;> rfl
def n2532 : Prim := .comp n1 n2531
theorem n2532_pure : n2532.noAsk=true := by simp only [n2532,Prim.noAsk,n1_pure,n2531_pure] <;> rfl
def n2533 : Prim := .pair n1065 n2532
theorem n2533_pure : n2533.noAsk=true := by simp only [n2533,Prim.noAsk,n1065_pure,n2532_pure] <;> rfl
def n2534 : Prim := .pair n379 n2533
theorem n2534_pure : n2534.noAsk=true := by simp only [n2534,Prim.noAsk,n379_pure,n2533_pure] <;> rfl
def n2535 : Prim := .comp n1 n2534
theorem n2535_pure : n2535.noAsk=true := by simp only [n2535,Prim.noAsk,n1_pure,n2534_pure] <;> rfl
def n2536 : Prim := .pair n1056 n2535
theorem n2536_pure : n2536.noAsk=true := by simp only [n2536,Prim.noAsk,n1056_pure,n2535_pure] <;> rfl
def n2537 : Prim := .pair n379 n2536
theorem n2537_pure : n2537.noAsk=true := by simp only [n2537,Prim.noAsk,n379_pure,n2536_pure] <;> rfl
def n2538 : Prim := .comp n1 n2537
theorem n2538_pure : n2538.noAsk=true := by simp only [n2538,Prim.noAsk,n1_pure,n2537_pure] <;> rfl
def n2539 : Prim := .pair n1080 n2538
theorem n2539_pure : n2539.noAsk=true := by simp only [n2539,Prim.noAsk,n1080_pure,n2538_pure] <;> rfl
def n2540 : Prim := .pair n379 n2539
theorem n2540_pure : n2540.noAsk=true := by simp only [n2540,Prim.noAsk,n379_pure,n2539_pure] <;> rfl
def n2541 : Prim := .comp n1 n2540
theorem n2541_pure : n2541.noAsk=true := by simp only [n2541,Prim.noAsk,n1_pure,n2540_pure] <;> rfl
def n2542 : Prim := .pair n1050 n2541
theorem n2542_pure : n2542.noAsk=true := by simp only [n2542,Prim.noAsk,n1050_pure,n2541_pure] <;> rfl
def n2543 : Prim := .pair n110 n2542
theorem n2543_pure : n2543.noAsk=true := by simp only [n2543,Prim.noAsk,n110_pure,n2542_pure] <;> rfl
def n2544 : Prim := .comp n1 n2543
theorem n2544_pure : n2544.noAsk=true := by simp only [n2544,Prim.noAsk,n1_pure,n2543_pure] <;> rfl
def n2545 : Prim := .pair n2517 n2544
theorem n2545_pure : n2545.noAsk=true := by simp only [n2545,Prim.noAsk,n2517_pure,n2544_pure] <;> rfl
def n2546 : Prim := .pair n379 n2545
theorem n2546_pure : n2546.noAsk=true := by simp only [n2546,Prim.noAsk,n379_pure,n2545_pure] <;> rfl
def n2547 : Prim := .comp n1 n2546
theorem n2547_pure : n2547.noAsk=true := by simp only [n2547,Prim.noAsk,n1_pure,n2546_pure] <;> rfl
def n2548 : Prim := .pair n1056 n2538
theorem n2548_pure : n2548.noAsk=true := by simp only [n2548,Prim.noAsk,n1056_pure,n2538_pure] <;> rfl
def n2549 : Prim := .pair n379 n2548
theorem n2549_pure : n2549.noAsk=true := by simp only [n2549,Prim.noAsk,n379_pure,n2548_pure] <;> rfl
def n2550 : Prim := .comp n1 n2549
theorem n2550_pure : n2550.noAsk=true := by simp only [n2550,Prim.noAsk,n1_pure,n2549_pure] <;> rfl
def n2551 : Prim := .pair n1080 n2550
theorem n2551_pure : n2551.noAsk=true := by simp only [n2551,Prim.noAsk,n1080_pure,n2550_pure] <;> rfl
def n2552 : Prim := .pair n379 n2551
theorem n2552_pure : n2552.noAsk=true := by simp only [n2552,Prim.noAsk,n379_pure,n2551_pure] <;> rfl
def n2553 : Prim := .comp n1 n2552
theorem n2553_pure : n2553.noAsk=true := by simp only [n2553,Prim.noAsk,n1_pure,n2552_pure] <;> rfl
def n2554 : Prim := .pair n1050 n2553
theorem n2554_pure : n2554.noAsk=true := by simp only [n2554,Prim.noAsk,n1050_pure,n2553_pure] <;> rfl
def n2555 : Prim := .pair n110 n2554
theorem n2555_pure : n2555.noAsk=true := by simp only [n2555,Prim.noAsk,n110_pure,n2554_pure] <;> rfl
def n2556 : Prim := .comp n1 n2555
theorem n2556_pure : n2556.noAsk=true := by simp only [n2556,Prim.noAsk,n1_pure,n2555_pure] <;> rfl
def n2557 : Prim := .pair n1841 n2556
theorem n2557_pure : n2557.noAsk=true := by simp only [n2557,Prim.noAsk,n1841_pure,n2556_pure] <;> rfl
def n2558 : Prim := .pair n379 n2557
theorem n2558_pure : n2558.noAsk=true := by simp only [n2558,Prim.noAsk,n379_pure,n2557_pure] <;> rfl
def n2559 : Prim := .comp n1 n2558
theorem n2559_pure : n2559.noAsk=true := by simp only [n2559,Prim.noAsk,n1_pure,n2558_pure] <;> rfl
def n2560 : Prim := .pair n2547 n2559
theorem n2560_pure : n2560.noAsk=true := by simp only [n2560,Prim.noAsk,n2547_pure,n2559_pure] <;> rfl
def n2561 : Prim := .pair n110 n2560
theorem n2561_pure : n2561.noAsk=true := by simp only [n2561,Prim.noAsk,n110_pure,n2560_pure] <;> rfl
def n2562 : Prim := .comp n1 n2561
theorem n2562_pure : n2562.noAsk=true := by simp only [n2562,Prim.noAsk,n1_pure,n2561_pure] <;> rfl
def n2563 : Prim := .pair n1065 n2562
theorem n2563_pure : n2563.noAsk=true := by simp only [n2563,Prim.noAsk,n1065_pure,n2562_pure] <;> rfl
def n2564 : Prim := .pair n379 n2563
theorem n2564_pure : n2564.noAsk=true := by simp only [n2564,Prim.noAsk,n379_pure,n2563_pure] <;> rfl
def n2565 : Prim := .comp n1 n2564
theorem n2565_pure : n2565.noAsk=true := by simp only [n2565,Prim.noAsk,n1_pure,n2564_pure] <;> rfl
def n2566 : Prim := .pair n2565 n1045
theorem n2566_pure : n2566.noAsk=true := by simp only [n2566,Prim.noAsk,n2565_pure,n1045_pure] <;> rfl
def n2567 : Prim := .pair n379 n2566
theorem n2567_pure : n2567.noAsk=true := by simp only [n2567,Prim.noAsk,n379_pure,n2566_pure] <;> rfl
def n2568 : Prim := .comp n1 n2567
theorem n2568_pure : n2568.noAsk=true := by simp only [n2568,Prim.noAsk,n1_pure,n2567_pure] <;> rfl
def n2569 : Prim := .pair n1038 n2568
theorem n2569_pure : n2569.noAsk=true := by simp only [n2569,Prim.noAsk,n1038_pure,n2568_pure] <;> rfl
def n2570 : Prim := .pair n114 n2569
theorem n2570_pure : n2570.noAsk=true := by simp only [n2570,Prim.noAsk,n114_pure,n2569_pure] <;> rfl
def n2571 : Prim := .comp n1 n2570
theorem n2571_pure : n2571.noAsk=true := by simp only [n2571,Prim.noAsk,n1_pure,n2570_pure] <;> rfl
def n2572 : Prim := .pair n1056 n2478
theorem n2572_pure : n2572.noAsk=true := by simp only [n2572,Prim.noAsk,n1056_pure,n2478_pure] <;> rfl
def n2573 : Prim := .pair n379 n2572
theorem n2573_pure : n2573.noAsk=true := by simp only [n2573,Prim.noAsk,n379_pure,n2572_pure] <;> rfl
def n2574 : Prim := .comp n1 n2573
theorem n2574_pure : n2574.noAsk=true := by simp only [n2574,Prim.noAsk,n1_pure,n2573_pure] <;> rfl
def n2575 : Prim := .pair n1080 n2574
theorem n2575_pure : n2575.noAsk=true := by simp only [n2575,Prim.noAsk,n1080_pure,n2574_pure] <;> rfl
def n2576 : Prim := .pair n379 n2575
theorem n2576_pure : n2576.noAsk=true := by simp only [n2576,Prim.noAsk,n379_pure,n2575_pure] <;> rfl
def n2577 : Prim := .comp n1 n2576
theorem n2577_pure : n2577.noAsk=true := by simp only [n2577,Prim.noAsk,n1_pure,n2576_pure] <;> rfl
def n2578 : Prim := .pair n1050 n2577
theorem n2578_pure : n2578.noAsk=true := by simp only [n2578,Prim.noAsk,n1050_pure,n2577_pure] <;> rfl
def n2579 : Prim := .pair n110 n2578
theorem n2579_pure : n2579.noAsk=true := by simp only [n2579,Prim.noAsk,n110_pure,n2578_pure] <;> rfl
def n2580 : Prim := .comp n1 n2579
theorem n2580_pure : n2580.noAsk=true := by simp only [n2580,Prim.noAsk,n1_pure,n2579_pure] <;> rfl
def n2581 : Prim := .pair n2571 n2580
theorem n2581_pure : n2581.noAsk=true := by simp only [n2581,Prim.noAsk,n2571_pure,n2580_pure] <;> rfl
def n2582 : Prim := .pair n379 n2581
theorem n2582_pure : n2582.noAsk=true := by simp only [n2582,Prim.noAsk,n379_pure,n2581_pure] <;> rfl
def n2583 : Prim := .comp n1 n2582
theorem n2583_pure : n2583.noAsk=true := by simp only [n2583,Prim.noAsk,n1_pure,n2582_pure] <;> rfl
def n2584 : Prim := .pair n2487 n2583
theorem n2584_pure : n2584.noAsk=true := by simp only [n2584,Prim.noAsk,n2487_pure,n2583_pure] <;> rfl
def n2585 : Prim := .pair n110 n2584
theorem n2585_pure : n2585.noAsk=true := by simp only [n2585,Prim.noAsk,n110_pure,n2584_pure] <;> rfl
def n2586 : Prim := .comp n1 n2585
theorem n2586_pure : n2586.noAsk=true := by simp only [n2586,Prim.noAsk,n1_pure,n2585_pure] <;> rfl
def n2587 : Prim := .pair n1065 n2586
theorem n2587_pure : n2587.noAsk=true := by simp only [n2587,Prim.noAsk,n1065_pure,n2586_pure] <;> rfl
def n2588 : Prim := .pair n379 n2587
theorem n2588_pure : n2588.noAsk=true := by simp only [n2588,Prim.noAsk,n379_pure,n2587_pure] <;> rfl
def n2589 : Prim := .comp n1 n2588
theorem n2589_pure : n2589.noAsk=true := by simp only [n2589,Prim.noAsk,n1_pure,n2588_pure] <;> rfl
def n2590 : Prim := .pair n2589 n1045
theorem n2590_pure : n2590.noAsk=true := by simp only [n2590,Prim.noAsk,n2589_pure,n1045_pure] <;> rfl
def n2591 : Prim := .pair n379 n2590
theorem n2591_pure : n2591.noAsk=true := by simp only [n2591,Prim.noAsk,n379_pure,n2590_pure] <;> rfl
def n2592 : Prim := .comp n1 n2591
theorem n2592_pure : n2592.noAsk=true := by simp only [n2592,Prim.noAsk,n1_pure,n2591_pure] <;> rfl
def n2593 : Prim := .pair n1038 n2592
theorem n2593_pure : n2593.noAsk=true := by simp only [n2593,Prim.noAsk,n1038_pure,n2592_pure] <;> rfl
def n2594 : Prim := .pair n114 n2593
theorem n2594_pure : n2594.noAsk=true := by simp only [n2594,Prim.noAsk,n114_pure,n2593_pure] <;> rfl
def n2595 : Prim := .comp n1 n2594
theorem n2595_pure : n2595.noAsk=true := by simp only [n2595,Prim.noAsk,n1_pure,n2594_pure] <;> rfl
def n2596 : Prim := .pair n1056 n2415
theorem n2596_pure : n2596.noAsk=true := by simp only [n2596,Prim.noAsk,n1056_pure,n2415_pure] <;> rfl
def n2597 : Prim := .pair n379 n2596
theorem n2597_pure : n2597.noAsk=true := by simp only [n2597,Prim.noAsk,n379_pure,n2596_pure] <;> rfl
def n2598 : Prim := .comp n1 n2597
theorem n2598_pure : n2598.noAsk=true := by simp only [n2598,Prim.noAsk,n1_pure,n2597_pure] <;> rfl
def n2599 : Prim := .pair n1080 n2598
theorem n2599_pure : n2599.noAsk=true := by simp only [n2599,Prim.noAsk,n1080_pure,n2598_pure] <;> rfl
def n2600 : Prim := .pair n379 n2599
theorem n2600_pure : n2600.noAsk=true := by simp only [n2600,Prim.noAsk,n379_pure,n2599_pure] <;> rfl
def n2601 : Prim := .comp n1 n2600
theorem n2601_pure : n2601.noAsk=true := by simp only [n2601,Prim.noAsk,n1_pure,n2600_pure] <;> rfl
def n2602 : Prim := .pair n1050 n2601
theorem n2602_pure : n2602.noAsk=true := by simp only [n2602,Prim.noAsk,n1050_pure,n2601_pure] <;> rfl
def n2603 : Prim := .pair n110 n2602
theorem n2603_pure : n2603.noAsk=true := by simp only [n2603,Prim.noAsk,n110_pure,n2602_pure] <;> rfl
def n2604 : Prim := .comp n1 n2603
theorem n2604_pure : n2604.noAsk=true := by simp only [n2604,Prim.noAsk,n1_pure,n2603_pure] <;> rfl
def n2605 : Prim := .pair n2595 n2604
theorem n2605_pure : n2605.noAsk=true := by simp only [n2605,Prim.noAsk,n2595_pure,n2604_pure] <;> rfl
def n2606 : Prim := .pair n379 n2605
theorem n2606_pure : n2606.noAsk=true := by simp only [n2606,Prim.noAsk,n379_pure,n2605_pure] <;> rfl
def n2607 : Prim := .comp n1 n2606
theorem n2607_pure : n2607.noAsk=true := by simp only [n2607,Prim.noAsk,n1_pure,n2606_pure] <;> rfl
def n2608 : Prim := .pair n2424 n2607
theorem n2608_pure : n2608.noAsk=true := by simp only [n2608,Prim.noAsk,n2424_pure,n2607_pure] <;> rfl
def n2609 : Prim := .pair n110 n2608
theorem n2609_pure : n2609.noAsk=true := by simp only [n2609,Prim.noAsk,n110_pure,n2608_pure] <;> rfl
def n2610 : Prim := .comp n1 n2609
theorem n2610_pure : n2610.noAsk=true := by simp only [n2610,Prim.noAsk,n1_pure,n2609_pure] <;> rfl
def n2611 : Prim := .pair n1065 n2610
theorem n2611_pure : n2611.noAsk=true := by simp only [n2611,Prim.noAsk,n1065_pure,n2610_pure] <;> rfl
def n2612 : Prim := .pair n379 n2611
theorem n2612_pure : n2612.noAsk=true := by simp only [n2612,Prim.noAsk,n379_pure,n2611_pure] <;> rfl
def n2613 : Prim := .comp n1 n2612
theorem n2613_pure : n2613.noAsk=true := by simp only [n2613,Prim.noAsk,n1_pure,n2612_pure] <;> rfl
def n2614 : Prim := .pair n2613 n1045
theorem n2614_pure : n2614.noAsk=true := by simp only [n2614,Prim.noAsk,n2613_pure,n1045_pure] <;> rfl
def n2615 : Prim := .pair n379 n2614
theorem n2615_pure : n2615.noAsk=true := by simp only [n2615,Prim.noAsk,n379_pure,n2614_pure] <;> rfl
def n2616 : Prim := .comp n1 n2615
theorem n2616_pure : n2616.noAsk=true := by simp only [n2616,Prim.noAsk,n1_pure,n2615_pure] <;> rfl
def n2617 : Prim := .pair n1038 n2616
theorem n2617_pure : n2617.noAsk=true := by simp only [n2617,Prim.noAsk,n1038_pure,n2616_pure] <;> rfl
def n2618 : Prim := .pair n114 n2617
theorem n2618_pure : n2618.noAsk=true := by simp only [n2618,Prim.noAsk,n114_pure,n2617_pure] <;> rfl
def n2619 : Prim := .comp n1 n2618
theorem n2619_pure : n2619.noAsk=true := by simp only [n2619,Prim.noAsk,n1_pure,n2618_pure] <;> rfl
def n2620 : Prim := .pair n1056 n2358
theorem n2620_pure : n2620.noAsk=true := by simp only [n2620,Prim.noAsk,n1056_pure,n2358_pure] <;> rfl
def n2621 : Prim := .pair n379 n2620
theorem n2621_pure : n2621.noAsk=true := by simp only [n2621,Prim.noAsk,n379_pure,n2620_pure] <;> rfl
def n2622 : Prim := .comp n1 n2621
theorem n2622_pure : n2622.noAsk=true := by simp only [n2622,Prim.noAsk,n1_pure,n2621_pure] <;> rfl
def n2623 : Prim := .pair n1080 n2622
theorem n2623_pure : n2623.noAsk=true := by simp only [n2623,Prim.noAsk,n1080_pure,n2622_pure] <;> rfl
def n2624 : Prim := .pair n379 n2623
theorem n2624_pure : n2624.noAsk=true := by simp only [n2624,Prim.noAsk,n379_pure,n2623_pure] <;> rfl
def n2625 : Prim := .comp n1 n2624
theorem n2625_pure : n2625.noAsk=true := by simp only [n2625,Prim.noAsk,n1_pure,n2624_pure] <;> rfl
def n2626 : Prim := .pair n1050 n2625
theorem n2626_pure : n2626.noAsk=true := by simp only [n2626,Prim.noAsk,n1050_pure,n2625_pure] <;> rfl
def n2627 : Prim := .pair n110 n2626
theorem n2627_pure : n2627.noAsk=true := by simp only [n2627,Prim.noAsk,n110_pure,n2626_pure] <;> rfl
def n2628 : Prim := .comp n1 n2627
theorem n2628_pure : n2628.noAsk=true := by simp only [n2628,Prim.noAsk,n1_pure,n2627_pure] <;> rfl
def n2629 : Prim := .pair n2619 n2628
theorem n2629_pure : n2629.noAsk=true := by simp only [n2629,Prim.noAsk,n2619_pure,n2628_pure] <;> rfl
def n2630 : Prim := .pair n379 n2629
theorem n2630_pure : n2630.noAsk=true := by simp only [n2630,Prim.noAsk,n379_pure,n2629_pure] <;> rfl
def n2631 : Prim := .comp n1 n2630
theorem n2631_pure : n2631.noAsk=true := by simp only [n2631,Prim.noAsk,n1_pure,n2630_pure] <;> rfl
def n2632 : Prim := .pair n2367 n2631
theorem n2632_pure : n2632.noAsk=true := by simp only [n2632,Prim.noAsk,n2367_pure,n2631_pure] <;> rfl
def n2633 : Prim := .pair n110 n2632
theorem n2633_pure : n2633.noAsk=true := by simp only [n2633,Prim.noAsk,n110_pure,n2632_pure] <;> rfl
def n2634 : Prim := .comp n1 n2633
theorem n2634_pure : n2634.noAsk=true := by simp only [n2634,Prim.noAsk,n1_pure,n2633_pure] <;> rfl
def n2635 : Prim := .pair n1065 n2634
theorem n2635_pure : n2635.noAsk=true := by simp only [n2635,Prim.noAsk,n1065_pure,n2634_pure] <;> rfl
def n2636 : Prim := .pair n379 n2635
theorem n2636_pure : n2636.noAsk=true := by simp only [n2636,Prim.noAsk,n379_pure,n2635_pure] <;> rfl
def n2637 : Prim := .comp n1 n2636
theorem n2637_pure : n2637.noAsk=true := by simp only [n2637,Prim.noAsk,n1_pure,n2636_pure] <;> rfl
def n2638 : Prim := .pair n2637 n1045
theorem n2638_pure : n2638.noAsk=true := by simp only [n2638,Prim.noAsk,n2637_pure,n1045_pure] <;> rfl
def n2639 : Prim := .pair n379 n2638
theorem n2639_pure : n2639.noAsk=true := by simp only [n2639,Prim.noAsk,n379_pure,n2638_pure] <;> rfl
def n2640 : Prim := .comp n1 n2639
theorem n2640_pure : n2640.noAsk=true := by simp only [n2640,Prim.noAsk,n1_pure,n2639_pure] <;> rfl
def n2641 : Prim := .pair n1038 n2640
theorem n2641_pure : n2641.noAsk=true := by simp only [n2641,Prim.noAsk,n1038_pure,n2640_pure] <;> rfl
def n2642 : Prim := .pair n114 n2641
theorem n2642_pure : n2642.noAsk=true := by simp only [n2642,Prim.noAsk,n114_pure,n2641_pure] <;> rfl
def n2643 : Prim := .comp n1 n2642
theorem n2643_pure : n2643.noAsk=true := by simp only [n2643,Prim.noAsk,n1_pure,n2642_pure] <;> rfl
def n2644 : Prim := .pair n1056 n2292
theorem n2644_pure : n2644.noAsk=true := by simp only [n2644,Prim.noAsk,n1056_pure,n2292_pure] <;> rfl
def n2645 : Prim := .pair n379 n2644
theorem n2645_pure : n2645.noAsk=true := by simp only [n2645,Prim.noAsk,n379_pure,n2644_pure] <;> rfl
def n2646 : Prim := .comp n1 n2645
theorem n2646_pure : n2646.noAsk=true := by simp only [n2646,Prim.noAsk,n1_pure,n2645_pure] <;> rfl
def n2647 : Prim := .pair n1080 n2646
theorem n2647_pure : n2647.noAsk=true := by simp only [n2647,Prim.noAsk,n1080_pure,n2646_pure] <;> rfl
def n2648 : Prim := .pair n379 n2647
theorem n2648_pure : n2648.noAsk=true := by simp only [n2648,Prim.noAsk,n379_pure,n2647_pure] <;> rfl
def n2649 : Prim := .comp n1 n2648
theorem n2649_pure : n2649.noAsk=true := by simp only [n2649,Prim.noAsk,n1_pure,n2648_pure] <;> rfl
def n2650 : Prim := .pair n1050 n2649
theorem n2650_pure : n2650.noAsk=true := by simp only [n2650,Prim.noAsk,n1050_pure,n2649_pure] <;> rfl
def n2651 : Prim := .pair n110 n2650
theorem n2651_pure : n2651.noAsk=true := by simp only [n2651,Prim.noAsk,n110_pure,n2650_pure] <;> rfl
def n2652 : Prim := .comp n1 n2651
theorem n2652_pure : n2652.noAsk=true := by simp only [n2652,Prim.noAsk,n1_pure,n2651_pure] <;> rfl
def n2653 : Prim := .pair n2643 n2652
theorem n2653_pure : n2653.noAsk=true := by simp only [n2653,Prim.noAsk,n2643_pure,n2652_pure] <;> rfl
def n2654 : Prim := .pair n379 n2653
theorem n2654_pure : n2654.noAsk=true := by simp only [n2654,Prim.noAsk,n379_pure,n2653_pure] <;> rfl
def n2655 : Prim := .comp n1 n2654
theorem n2655_pure : n2655.noAsk=true := by simp only [n2655,Prim.noAsk,n1_pure,n2654_pure] <;> rfl
def n2656 : Prim := .pair n2301 n2655
theorem n2656_pure : n2656.noAsk=true := by simp only [n2656,Prim.noAsk,n2301_pure,n2655_pure] <;> rfl
def n2657 : Prim := .pair n110 n2656
theorem n2657_pure : n2657.noAsk=true := by simp only [n2657,Prim.noAsk,n110_pure,n2656_pure] <;> rfl
def n2658 : Prim := .comp n1 n2657
theorem n2658_pure : n2658.noAsk=true := by simp only [n2658,Prim.noAsk,n1_pure,n2657_pure] <;> rfl
def n2659 : Prim := .pair n1065 n2658
theorem n2659_pure : n2659.noAsk=true := by simp only [n2659,Prim.noAsk,n1065_pure,n2658_pure] <;> rfl
def n2660 : Prim := .pair n379 n2659
theorem n2660_pure : n2660.noAsk=true := by simp only [n2660,Prim.noAsk,n379_pure,n2659_pure] <;> rfl
def n2661 : Prim := .comp n1 n2660
theorem n2661_pure : n2661.noAsk=true := by simp only [n2661,Prim.noAsk,n1_pure,n2660_pure] <;> rfl
def n2662 : Prim := .pair n2661 n1045
theorem n2662_pure : n2662.noAsk=true := by simp only [n2662,Prim.noAsk,n2661_pure,n1045_pure] <;> rfl
def n2663 : Prim := .pair n379 n2662
theorem n2663_pure : n2663.noAsk=true := by simp only [n2663,Prim.noAsk,n379_pure,n2662_pure] <;> rfl
def n2664 : Prim := .comp n1 n2663
theorem n2664_pure : n2664.noAsk=true := by simp only [n2664,Prim.noAsk,n1_pure,n2663_pure] <;> rfl
def n2665 : Prim := .pair n1038 n2664
theorem n2665_pure : n2665.noAsk=true := by simp only [n2665,Prim.noAsk,n1038_pure,n2664_pure] <;> rfl
def n2666 : Prim := .pair n114 n2665
theorem n2666_pure : n2666.noAsk=true := by simp only [n2666,Prim.noAsk,n114_pure,n2665_pure] <;> rfl
def n2667 : Prim := .comp n1 n2666
theorem n2667_pure : n2667.noAsk=true := by simp only [n2667,Prim.noAsk,n1_pure,n2666_pure] <;> rfl
def n2668 : Prim := .pair n1056 n2045
theorem n2668_pure : n2668.noAsk=true := by simp only [n2668,Prim.noAsk,n1056_pure,n2045_pure] <;> rfl
def n2669 : Prim := .pair n379 n2668
theorem n2669_pure : n2669.noAsk=true := by simp only [n2669,Prim.noAsk,n379_pure,n2668_pure] <;> rfl
def n2670 : Prim := .comp n1 n2669
theorem n2670_pure : n2670.noAsk=true := by simp only [n2670,Prim.noAsk,n1_pure,n2669_pure] <;> rfl
def n2671 : Prim := .pair n1080 n2670
theorem n2671_pure : n2671.noAsk=true := by simp only [n2671,Prim.noAsk,n1080_pure,n2670_pure] <;> rfl
def n2672 : Prim := .pair n379 n2671
theorem n2672_pure : n2672.noAsk=true := by simp only [n2672,Prim.noAsk,n379_pure,n2671_pure] <;> rfl
def n2673 : Prim := .comp n1 n2672
theorem n2673_pure : n2673.noAsk=true := by simp only [n2673,Prim.noAsk,n1_pure,n2672_pure] <;> rfl
def n2674 : Prim := .pair n1050 n2673
theorem n2674_pure : n2674.noAsk=true := by simp only [n2674,Prim.noAsk,n1050_pure,n2673_pure] <;> rfl
def n2675 : Prim := .pair n110 n2674
theorem n2675_pure : n2675.noAsk=true := by simp only [n2675,Prim.noAsk,n110_pure,n2674_pure] <;> rfl
def n2676 : Prim := .comp n1 n2675
theorem n2676_pure : n2676.noAsk=true := by simp only [n2676,Prim.noAsk,n1_pure,n2675_pure] <;> rfl
def n2677 : Prim := .pair n2667 n2676
theorem n2677_pure : n2677.noAsk=true := by simp only [n2677,Prim.noAsk,n2667_pure,n2676_pure] <;> rfl
def n2678 : Prim := .pair n379 n2677
theorem n2678_pure : n2678.noAsk=true := by simp only [n2678,Prim.noAsk,n379_pure,n2677_pure] <;> rfl
def n2679 : Prim := .comp n1 n2678
theorem n2679_pure : n2679.noAsk=true := by simp only [n2679,Prim.noAsk,n1_pure,n2678_pure] <;> rfl
def n2680 : Prim := .pair n2054 n2679
theorem n2680_pure : n2680.noAsk=true := by simp only [n2680,Prim.noAsk,n2054_pure,n2679_pure] <;> rfl
def n2681 : Prim := .pair n110 n2680
theorem n2681_pure : n2681.noAsk=true := by simp only [n2681,Prim.noAsk,n110_pure,n2680_pure] <;> rfl
def n2682 : Prim := .comp n1 n2681
theorem n2682_pure : n2682.noAsk=true := by simp only [n2682,Prim.noAsk,n1_pure,n2681_pure] <;> rfl
def n2683 : Prim := .pair n1065 n2682
theorem n2683_pure : n2683.noAsk=true := by simp only [n2683,Prim.noAsk,n1065_pure,n2682_pure] <;> rfl
def n2684 : Prim := .pair n379 n2683
theorem n2684_pure : n2684.noAsk=true := by simp only [n2684,Prim.noAsk,n379_pure,n2683_pure] <;> rfl
def n2685 : Prim := .comp n1 n2684
theorem n2685_pure : n2685.noAsk=true := by simp only [n2685,Prim.noAsk,n1_pure,n2684_pure] <;> rfl
def n2686 : Prim := .pair n2685 n1045
theorem n2686_pure : n2686.noAsk=true := by simp only [n2686,Prim.noAsk,n2685_pure,n1045_pure] <;> rfl
def n2687 : Prim := .pair n379 n2686
theorem n2687_pure : n2687.noAsk=true := by simp only [n2687,Prim.noAsk,n379_pure,n2686_pure] <;> rfl
def n2688 : Prim := .comp n1 n2687
theorem n2688_pure : n2688.noAsk=true := by simp only [n2688,Prim.noAsk,n1_pure,n2687_pure] <;> rfl
def n2689 : Prim := .pair n1038 n2688
theorem n2689_pure : n2689.noAsk=true := by simp only [n2689,Prim.noAsk,n1038_pure,n2688_pure] <;> rfl
def n2690 : Prim := .pair n114 n2689
theorem n2690_pure : n2690.noAsk=true := by simp only [n2690,Prim.noAsk,n114_pure,n2689_pure] <;> rfl
def n2691 : Prim := .comp n1 n2690
theorem n2691_pure : n2691.noAsk=true := by simp only [n2691,Prim.noAsk,n1_pure,n2690_pure] <;> rfl
def n2692 : Prim := .pair n1056 n2000
theorem n2692_pure : n2692.noAsk=true := by simp only [n2692,Prim.noAsk,n1056_pure,n2000_pure] <;> rfl
def n2693 : Prim := .pair n379 n2692
theorem n2693_pure : n2693.noAsk=true := by simp only [n2693,Prim.noAsk,n379_pure,n2692_pure] <;> rfl
def n2694 : Prim := .comp n1 n2693
theorem n2694_pure : n2694.noAsk=true := by simp only [n2694,Prim.noAsk,n1_pure,n2693_pure] <;> rfl
def n2695 : Prim := .pair n1080 n2694
theorem n2695_pure : n2695.noAsk=true := by simp only [n2695,Prim.noAsk,n1080_pure,n2694_pure] <;> rfl
def n2696 : Prim := .pair n379 n2695
theorem n2696_pure : n2696.noAsk=true := by simp only [n2696,Prim.noAsk,n379_pure,n2695_pure] <;> rfl
def n2697 : Prim := .comp n1 n2696
theorem n2697_pure : n2697.noAsk=true := by simp only [n2697,Prim.noAsk,n1_pure,n2696_pure] <;> rfl
def n2698 : Prim := .pair n1050 n2697
theorem n2698_pure : n2698.noAsk=true := by simp only [n2698,Prim.noAsk,n1050_pure,n2697_pure] <;> rfl
def n2699 : Prim := .pair n110 n2698
theorem n2699_pure : n2699.noAsk=true := by simp only [n2699,Prim.noAsk,n110_pure,n2698_pure] <;> rfl
def n2700 : Prim := .comp n1 n2699
theorem n2700_pure : n2700.noAsk=true := by simp only [n2700,Prim.noAsk,n1_pure,n2699_pure] <;> rfl
def n2701 : Prim := .pair n2691 n2700
theorem n2701_pure : n2701.noAsk=true := by simp only [n2701,Prim.noAsk,n2691_pure,n2700_pure] <;> rfl
def n2702 : Prim := .pair n379 n2701
theorem n2702_pure : n2702.noAsk=true := by simp only [n2702,Prim.noAsk,n379_pure,n2701_pure] <;> rfl
def n2703 : Prim := .comp n1 n2702
theorem n2703_pure : n2703.noAsk=true := by simp only [n2703,Prim.noAsk,n1_pure,n2702_pure] <;> rfl
def n2704 : Prim := .pair n2009 n2703
theorem n2704_pure : n2704.noAsk=true := by simp only [n2704,Prim.noAsk,n2009_pure,n2703_pure] <;> rfl
def n2705 : Prim := .pair n110 n2704
theorem n2705_pure : n2705.noAsk=true := by simp only [n2705,Prim.noAsk,n110_pure,n2704_pure] <;> rfl
def n2706 : Prim := .comp n1 n2705
theorem n2706_pure : n2706.noAsk=true := by simp only [n2706,Prim.noAsk,n1_pure,n2705_pure] <;> rfl
def n2707 : Prim := .pair n1065 n2706
theorem n2707_pure : n2707.noAsk=true := by simp only [n2707,Prim.noAsk,n1065_pure,n2706_pure] <;> rfl
def n2708 : Prim := .pair n379 n2707
theorem n2708_pure : n2708.noAsk=true := by simp only [n2708,Prim.noAsk,n379_pure,n2707_pure] <;> rfl
def n2709 : Prim := .comp n1 n2708
theorem n2709_pure : n2709.noAsk=true := by simp only [n2709,Prim.noAsk,n1_pure,n2708_pure] <;> rfl
def n2710 : Prim := .pair n2709 n1045
theorem n2710_pure : n2710.noAsk=true := by simp only [n2710,Prim.noAsk,n2709_pure,n1045_pure] <;> rfl
def n2711 : Prim := .pair n379 n2710
theorem n2711_pure : n2711.noAsk=true := by simp only [n2711,Prim.noAsk,n379_pure,n2710_pure] <;> rfl
def n2712 : Prim := .comp n1 n2711
theorem n2712_pure : n2712.noAsk=true := by simp only [n2712,Prim.noAsk,n1_pure,n2711_pure] <;> rfl
def n2713 : Prim := .pair n1038 n2712
theorem n2713_pure : n2713.noAsk=true := by simp only [n2713,Prim.noAsk,n1038_pure,n2712_pure] <;> rfl
def n2714 : Prim := .pair n114 n2713
theorem n2714_pure : n2714.noAsk=true := by simp only [n2714,Prim.noAsk,n114_pure,n2713_pure] <;> rfl
def n2715 : Prim := .comp n1 n2714
theorem n2715_pure : n2715.noAsk=true := by simp only [n2715,Prim.noAsk,n1_pure,n2714_pure] <;> rfl
def n2716 : Prim := .pair n1056 n1955
theorem n2716_pure : n2716.noAsk=true := by simp only [n2716,Prim.noAsk,n1056_pure,n1955_pure] <;> rfl
def n2717 : Prim := .pair n379 n2716
theorem n2717_pure : n2717.noAsk=true := by simp only [n2717,Prim.noAsk,n379_pure,n2716_pure] <;> rfl
def n2718 : Prim := .comp n1 n2717
theorem n2718_pure : n2718.noAsk=true := by simp only [n2718,Prim.noAsk,n1_pure,n2717_pure] <;> rfl
def n2719 : Prim := .pair n1080 n2718
theorem n2719_pure : n2719.noAsk=true := by simp only [n2719,Prim.noAsk,n1080_pure,n2718_pure] <;> rfl
def n2720 : Prim := .pair n379 n2719
theorem n2720_pure : n2720.noAsk=true := by simp only [n2720,Prim.noAsk,n379_pure,n2719_pure] <;> rfl
def n2721 : Prim := .comp n1 n2720
theorem n2721_pure : n2721.noAsk=true := by simp only [n2721,Prim.noAsk,n1_pure,n2720_pure] <;> rfl
def n2722 : Prim := .pair n1050 n2721
theorem n2722_pure : n2722.noAsk=true := by simp only [n2722,Prim.noAsk,n1050_pure,n2721_pure] <;> rfl
def n2723 : Prim := .pair n110 n2722
theorem n2723_pure : n2723.noAsk=true := by simp only [n2723,Prim.noAsk,n110_pure,n2722_pure] <;> rfl
def n2724 : Prim := .comp n1 n2723
theorem n2724_pure : n2724.noAsk=true := by simp only [n2724,Prim.noAsk,n1_pure,n2723_pure] <;> rfl
def n2725 : Prim := .pair n2715 n2724
theorem n2725_pure : n2725.noAsk=true := by simp only [n2725,Prim.noAsk,n2715_pure,n2724_pure] <;> rfl
def n2726 : Prim := .pair n379 n2725
theorem n2726_pure : n2726.noAsk=true := by simp only [n2726,Prim.noAsk,n379_pure,n2725_pure] <;> rfl
def n2727 : Prim := .comp n1 n2726
theorem n2727_pure : n2727.noAsk=true := by simp only [n2727,Prim.noAsk,n1_pure,n2726_pure] <;> rfl
def n2728 : Prim := .pair n1964 n2727
theorem n2728_pure : n2728.noAsk=true := by simp only [n2728,Prim.noAsk,n1964_pure,n2727_pure] <;> rfl
def n2729 : Prim := .pair n110 n2728
theorem n2729_pure : n2729.noAsk=true := by simp only [n2729,Prim.noAsk,n110_pure,n2728_pure] <;> rfl
def n2730 : Prim := .comp n1 n2729
theorem n2730_pure : n2730.noAsk=true := by simp only [n2730,Prim.noAsk,n1_pure,n2729_pure] <;> rfl
def n2731 : Prim := .pair n1065 n2730
theorem n2731_pure : n2731.noAsk=true := by simp only [n2731,Prim.noAsk,n1065_pure,n2730_pure] <;> rfl
def n2732 : Prim := .pair n379 n2731
theorem n2732_pure : n2732.noAsk=true := by simp only [n2732,Prim.noAsk,n379_pure,n2731_pure] <;> rfl
def n2733 : Prim := .comp n1 n2732
theorem n2733_pure : n2733.noAsk=true := by simp only [n2733,Prim.noAsk,n1_pure,n2732_pure] <;> rfl
def n2734 : Prim := .pair n2733 n1045
theorem n2734_pure : n2734.noAsk=true := by simp only [n2734,Prim.noAsk,n2733_pure,n1045_pure] <;> rfl
def n2735 : Prim := .pair n379 n2734
theorem n2735_pure : n2735.noAsk=true := by simp only [n2735,Prim.noAsk,n379_pure,n2734_pure] <;> rfl
def n2736 : Prim := .comp n1 n2735
theorem n2736_pure : n2736.noAsk=true := by simp only [n2736,Prim.noAsk,n1_pure,n2735_pure] <;> rfl
def n2737 : Prim := .pair n1038 n2736
theorem n2737_pure : n2737.noAsk=true := by simp only [n2737,Prim.noAsk,n1038_pure,n2736_pure] <;> rfl
def n2738 : Prim := .pair n114 n2737
theorem n2738_pure : n2738.noAsk=true := by simp only [n2738,Prim.noAsk,n114_pure,n2737_pure] <;> rfl
def n2739 : Prim := .comp n1 n2738
theorem n2739_pure : n2739.noAsk=true := by simp only [n2739,Prim.noAsk,n1_pure,n2738_pure] <;> rfl
def n2740 : Prim := .pair n1056 n1907
theorem n2740_pure : n2740.noAsk=true := by simp only [n2740,Prim.noAsk,n1056_pure,n1907_pure] <;> rfl
def n2741 : Prim := .pair n379 n2740
theorem n2741_pure : n2741.noAsk=true := by simp only [n2741,Prim.noAsk,n379_pure,n2740_pure] <;> rfl
def n2742 : Prim := .comp n1 n2741
theorem n2742_pure : n2742.noAsk=true := by simp only [n2742,Prim.noAsk,n1_pure,n2741_pure] <;> rfl
def n2743 : Prim := .pair n1080 n2742
theorem n2743_pure : n2743.noAsk=true := by simp only [n2743,Prim.noAsk,n1080_pure,n2742_pure] <;> rfl
def n2744 : Prim := .pair n379 n2743
theorem n2744_pure : n2744.noAsk=true := by simp only [n2744,Prim.noAsk,n379_pure,n2743_pure] <;> rfl
def n2745 : Prim := .comp n1 n2744
theorem n2745_pure : n2745.noAsk=true := by simp only [n2745,Prim.noAsk,n1_pure,n2744_pure] <;> rfl
def n2746 : Prim := .pair n1050 n2745
theorem n2746_pure : n2746.noAsk=true := by simp only [n2746,Prim.noAsk,n1050_pure,n2745_pure] <;> rfl
def n2747 : Prim := .pair n110 n2746
theorem n2747_pure : n2747.noAsk=true := by simp only [n2747,Prim.noAsk,n110_pure,n2746_pure] <;> rfl
def n2748 : Prim := .comp n1 n2747
theorem n2748_pure : n2748.noAsk=true := by simp only [n2748,Prim.noAsk,n1_pure,n2747_pure] <;> rfl
def n2749 : Prim := .pair n2739 n2748
theorem n2749_pure : n2749.noAsk=true := by simp only [n2749,Prim.noAsk,n2739_pure,n2748_pure] <;> rfl
def n2750 : Prim := .pair n379 n2749
theorem n2750_pure : n2750.noAsk=true := by simp only [n2750,Prim.noAsk,n379_pure,n2749_pure] <;> rfl
def n2751 : Prim := .comp n1 n2750
theorem n2751_pure : n2751.noAsk=true := by simp only [n2751,Prim.noAsk,n1_pure,n2750_pure] <;> rfl
def n2752 : Prim := .pair n1916 n2751
theorem n2752_pure : n2752.noAsk=true := by simp only [n2752,Prim.noAsk,n1916_pure,n2751_pure] <;> rfl
def n2753 : Prim := .pair n110 n2752
theorem n2753_pure : n2753.noAsk=true := by simp only [n2753,Prim.noAsk,n110_pure,n2752_pure] <;> rfl
def n2754 : Prim := .comp n1 n2753
theorem n2754_pure : n2754.noAsk=true := by simp only [n2754,Prim.noAsk,n1_pure,n2753_pure] <;> rfl
def n2755 : Prim := .pair n1065 n2754
theorem n2755_pure : n2755.noAsk=true := by simp only [n2755,Prim.noAsk,n1065_pure,n2754_pure] <;> rfl
def n2756 : Prim := .pair n379 n2755
theorem n2756_pure : n2756.noAsk=true := by simp only [n2756,Prim.noAsk,n379_pure,n2755_pure] <;> rfl
def n2757 : Prim := .comp n1 n2756
theorem n2757_pure : n2757.noAsk=true := by simp only [n2757,Prim.noAsk,n1_pure,n2756_pure] <;> rfl
def n2758 : Prim := .pair n2757 n1045
theorem n2758_pure : n2758.noAsk=true := by simp only [n2758,Prim.noAsk,n2757_pure,n1045_pure] <;> rfl
def n2759 : Prim := .pair n379 n2758
theorem n2759_pure : n2759.noAsk=true := by simp only [n2759,Prim.noAsk,n379_pure,n2758_pure] <;> rfl
def n2760 : Prim := .comp n1 n2759
theorem n2760_pure : n2760.noAsk=true := by simp only [n2760,Prim.noAsk,n1_pure,n2759_pure] <;> rfl
def n2761 : Prim := .pair n1038 n2760
theorem n2761_pure : n2761.noAsk=true := by simp only [n2761,Prim.noAsk,n1038_pure,n2760_pure] <;> rfl
def n2762 : Prim := .pair n114 n2761
theorem n2762_pure : n2762.noAsk=true := by simp only [n2762,Prim.noAsk,n114_pure,n2761_pure] <;> rfl
def n2763 : Prim := .comp n1 n2762
theorem n2763_pure : n2763.noAsk=true := by simp only [n2763,Prim.noAsk,n1_pure,n2762_pure] <;> rfl
def n2764 : Prim := .pair n1098 n1038
theorem n2764_pure : n2764.noAsk=true := by simp only [n2764,Prim.noAsk,n1098_pure,n1038_pure] <;> rfl
def n2765 : Prim := .pair n110 n2764
theorem n2765_pure : n2765.noAsk=true := by simp only [n2765,Prim.noAsk,n110_pure,n2764_pure] <;> rfl
def n2766 : Prim := .comp n1 n2765
theorem n2766_pure : n2766.noAsk=true := by simp only [n2766,Prim.noAsk,n1_pure,n2765_pure] <;> rfl
def n2767 : Prim := .pair n1368 n2766
theorem n2767_pure : n2767.noAsk=true := by simp only [n2767,Prim.noAsk,n1368_pure,n2766_pure] <;> rfl
def n2768 : Prim := .pair n379 n2767
theorem n2768_pure : n2768.noAsk=true := by simp only [n2768,Prim.noAsk,n379_pure,n2767_pure] <;> rfl
def n2769 : Prim := .comp n1 n2768
theorem n2769_pure : n2769.noAsk=true := by simp only [n2769,Prim.noAsk,n1_pure,n2768_pure] <;> rfl
def n2770 : Prim := .pair n1038 n1098
theorem n2770_pure : n2770.noAsk=true := by simp only [n2770,Prim.noAsk,n1038_pure,n1098_pure] <;> rfl
def n2771 : Prim := .pair n110 n2770
theorem n2771_pure : n2771.noAsk=true := by simp only [n2771,Prim.noAsk,n110_pure,n2770_pure] <;> rfl
def n2772 : Prim := .comp n1 n2771
theorem n2772_pure : n2772.noAsk=true := by simp only [n2772,Prim.noAsk,n1_pure,n2771_pure] <;> rfl
def n2773 : Prim := .pair n1368 n2772
theorem n2773_pure : n2773.noAsk=true := by simp only [n2773,Prim.noAsk,n1368_pure,n2772_pure] <;> rfl
def n2774 : Prim := .pair n379 n2773
theorem n2774_pure : n2774.noAsk=true := by simp only [n2774,Prim.noAsk,n379_pure,n2773_pure] <;> rfl
def n2775 : Prim := .comp n1 n2774
theorem n2775_pure : n2775.noAsk=true := by simp only [n2775,Prim.noAsk,n1_pure,n2774_pure] <;> rfl
def n2776 : Prim := .pair n2769 n2775
theorem n2776_pure : n2776.noAsk=true := by simp only [n2776,Prim.noAsk,n2769_pure,n2775_pure] <;> rfl
def n2777 : Prim := .pair n110 n2776
theorem n2777_pure : n2777.noAsk=true := by simp only [n2777,Prim.noAsk,n110_pure,n2776_pure] <;> rfl
def n2778 : Prim := .comp n1 n2777
theorem n2778_pure : n2778.noAsk=true := by simp only [n2778,Prim.noAsk,n1_pure,n2777_pure] <;> rfl
def n2779 : Prim := .pair n1065 n2778
theorem n2779_pure : n2779.noAsk=true := by simp only [n2779,Prim.noAsk,n1065_pure,n2778_pure] <;> rfl
def n2780 : Prim := .pair n379 n2779
theorem n2780_pure : n2780.noAsk=true := by simp only [n2780,Prim.noAsk,n379_pure,n2779_pure] <;> rfl
def n2781 : Prim := .comp n1 n2780
theorem n2781_pure : n2781.noAsk=true := by simp only [n2781,Prim.noAsk,n1_pure,n2780_pure] <;> rfl
def n2782 : Prim := .pair n1056 n2781
theorem n2782_pure : n2782.noAsk=true := by simp only [n2782,Prim.noAsk,n1056_pure,n2781_pure] <;> rfl
def n2783 : Prim := .pair n379 n2782
theorem n2783_pure : n2783.noAsk=true := by simp only [n2783,Prim.noAsk,n379_pure,n2782_pure] <;> rfl
def n2784 : Prim := .comp n1 n2783
theorem n2784_pure : n2784.noAsk=true := by simp only [n2784,Prim.noAsk,n1_pure,n2783_pure] <;> rfl
def n2785 : Prim := .pair n1080 n2784
theorem n2785_pure : n2785.noAsk=true := by simp only [n2785,Prim.noAsk,n1080_pure,n2784_pure] <;> rfl
def n2786 : Prim := .pair n379 n2785
theorem n2786_pure : n2786.noAsk=true := by simp only [n2786,Prim.noAsk,n379_pure,n2785_pure] <;> rfl
def n2787 : Prim := .comp n1 n2786
theorem n2787_pure : n2787.noAsk=true := by simp only [n2787,Prim.noAsk,n1_pure,n2786_pure] <;> rfl
def n2788 : Prim := .pair n1050 n2787
theorem n2788_pure : n2788.noAsk=true := by simp only [n2788,Prim.noAsk,n1050_pure,n2787_pure] <;> rfl
def n2789 : Prim := .pair n110 n2788
theorem n2789_pure : n2789.noAsk=true := by simp only [n2789,Prim.noAsk,n110_pure,n2788_pure] <;> rfl
def n2790 : Prim := .comp n1 n2789
theorem n2790_pure : n2790.noAsk=true := by simp only [n2790,Prim.noAsk,n1_pure,n2789_pure] <;> rfl
def n2791 : Prim := .pair n2763 n2790
theorem n2791_pure : n2791.noAsk=true := by simp only [n2791,Prim.noAsk,n2763_pure,n2790_pure] <;> rfl
def n2792 : Prim := .pair n379 n2791
theorem n2792_pure : n2792.noAsk=true := by simp only [n2792,Prim.noAsk,n379_pure,n2791_pure] <;> rfl
def n2793 : Prim := .comp n1 n2792
theorem n2793_pure : n2793.noAsk=true := by simp only [n2793,Prim.noAsk,n1_pure,n2792_pure] <;> rfl
def n2794 : Prim := .pair n1151 n1107
theorem n2794_pure : n2794.noAsk=true := by simp only [n2794,Prim.noAsk,n1151_pure,n1107_pure] <;> rfl
def n2795 : Prim := .pair n110 n2794
theorem n2795_pure : n2795.noAsk=true := by simp only [n2795,Prim.noAsk,n110_pure,n2794_pure] <;> rfl
def n2796 : Prim := .comp n1 n2795
theorem n2796_pure : n2796.noAsk=true := by simp only [n2796,Prim.noAsk,n1_pure,n2795_pure] <;> rfl
def n2797 : Prim := .pair n1370 n2796
theorem n2797_pure : n2797.noAsk=true := by simp only [n2797,Prim.noAsk,n1370_pure,n2796_pure] <;> rfl
def n2798 : Prim := .pair n110 n2797
theorem n2798_pure : n2798.noAsk=true := by simp only [n2798,Prim.noAsk,n110_pure,n2797_pure] <;> rfl
def n2799 : Prim := .comp n1 n2798
theorem n2799_pure : n2799.noAsk=true := by simp only [n2799,Prim.noAsk,n1_pure,n2798_pure] <;> rfl
def n2800 : Prim := .pair n2799 n1045
theorem n2800_pure : n2800.noAsk=true := by simp only [n2800,Prim.noAsk,n2799_pure,n1045_pure] <;> rfl
def n2801 : Prim := .pair n379 n2800
theorem n2801_pure : n2801.noAsk=true := by simp only [n2801,Prim.noAsk,n379_pure,n2800_pure] <;> rfl
def n2802 : Prim := .comp n1 n2801
theorem n2802_pure : n2802.noAsk=true := by simp only [n2802,Prim.noAsk,n1_pure,n2801_pure] <;> rfl
def n2803 : Prim := .pair n1038 n2802
theorem n2803_pure : n2803.noAsk=true := by simp only [n2803,Prim.noAsk,n1038_pure,n2802_pure] <;> rfl
def n2804 : Prim := .pair n114 n2803
theorem n2804_pure : n2804.noAsk=true := by simp only [n2804,Prim.noAsk,n114_pure,n2803_pure] <;> rfl
def n2805 : Prim := .comp n1 n2804
theorem n2805_pure : n2805.noAsk=true := by simp only [n2805,Prim.noAsk,n1_pure,n2804_pure] <;> rfl
def n2806 : Prim := .pair n1865 n1038
theorem n2806_pure : n2806.noAsk=true := by simp only [n2806,Prim.noAsk,n1865_pure,n1038_pure] <;> rfl
def n2807 : Prim := .pair n110 n2806
theorem n2807_pure : n2807.noAsk=true := by simp only [n2807,Prim.noAsk,n110_pure,n2806_pure] <;> rfl
def n2808 : Prim := .comp n1 n2807
theorem n2808_pure : n2808.noAsk=true := by simp only [n2808,Prim.noAsk,n1_pure,n2807_pure] <;> rfl
def n2809 : Prim := .pair n1368 n2808
theorem n2809_pure : n2809.noAsk=true := by simp only [n2809,Prim.noAsk,n1368_pure,n2808_pure] <;> rfl
def n2810 : Prim := .pair n379 n2809
theorem n2810_pure : n2810.noAsk=true := by simp only [n2810,Prim.noAsk,n379_pure,n2809_pure] <;> rfl
def n2811 : Prim := .comp n1 n2810
theorem n2811_pure : n2811.noAsk=true := by simp only [n2811,Prim.noAsk,n1_pure,n2810_pure] <;> rfl
def n2812 : Prim := .pair n1368 n1868
theorem n2812_pure : n2812.noAsk=true := by simp only [n2812,Prim.noAsk,n1368_pure,n1868_pure] <;> rfl
def n2813 : Prim := .pair n379 n2812
theorem n2813_pure : n2813.noAsk=true := by simp only [n2813,Prim.noAsk,n379_pure,n2812_pure] <;> rfl
def n2814 : Prim := .comp n1 n2813
theorem n2814_pure : n2814.noAsk=true := by simp only [n2814,Prim.noAsk,n1_pure,n2813_pure] <;> rfl
def n2815 : Prim := .pair n2811 n2814
theorem n2815_pure : n2815.noAsk=true := by simp only [n2815,Prim.noAsk,n2811_pure,n2814_pure] <;> rfl
def n2816 : Prim := .pair n110 n2815
theorem n2816_pure : n2816.noAsk=true := by simp only [n2816,Prim.noAsk,n110_pure,n2815_pure] <;> rfl
def n2817 : Prim := .comp n1 n2816
theorem n2817_pure : n2817.noAsk=true := by simp only [n2817,Prim.noAsk,n1_pure,n2816_pure] <;> rfl
def n2818 : Prim := .pair n1065 n2817
theorem n2818_pure : n2818.noAsk=true := by simp only [n2818,Prim.noAsk,n1065_pure,n2817_pure] <;> rfl
def n2819 : Prim := .pair n379 n2818
theorem n2819_pure : n2819.noAsk=true := by simp only [n2819,Prim.noAsk,n379_pure,n2818_pure] <;> rfl
def n2820 : Prim := .comp n1 n2819
theorem n2820_pure : n2820.noAsk=true := by simp only [n2820,Prim.noAsk,n1_pure,n2819_pure] <;> rfl
def n2821 : Prim := .pair n1056 n2820
theorem n2821_pure : n2821.noAsk=true := by simp only [n2821,Prim.noAsk,n1056_pure,n2820_pure] <;> rfl
def n2822 : Prim := .pair n379 n2821
theorem n2822_pure : n2822.noAsk=true := by simp only [n2822,Prim.noAsk,n379_pure,n2821_pure] <;> rfl
def n2823 : Prim := .comp n1 n2822
theorem n2823_pure : n2823.noAsk=true := by simp only [n2823,Prim.noAsk,n1_pure,n2822_pure] <;> rfl
def n2824 : Prim := .pair n1080 n2823
theorem n2824_pure : n2824.noAsk=true := by simp only [n2824,Prim.noAsk,n1080_pure,n2823_pure] <;> rfl
def n2825 : Prim := .pair n379 n2824
theorem n2825_pure : n2825.noAsk=true := by simp only [n2825,Prim.noAsk,n379_pure,n2824_pure] <;> rfl
def n2826 : Prim := .comp n1 n2825
theorem n2826_pure : n2826.noAsk=true := by simp only [n2826,Prim.noAsk,n1_pure,n2825_pure] <;> rfl
def n2827 : Prim := .pair n1050 n2826
theorem n2827_pure : n2827.noAsk=true := by simp only [n2827,Prim.noAsk,n1050_pure,n2826_pure] <;> rfl
def n2828 : Prim := .pair n110 n2827
theorem n2828_pure : n2828.noAsk=true := by simp only [n2828,Prim.noAsk,n110_pure,n2827_pure] <;> rfl
def n2829 : Prim := .comp n1 n2828
theorem n2829_pure : n2829.noAsk=true := by simp only [n2829,Prim.noAsk,n1_pure,n2828_pure] <;> rfl
def n2830 : Prim := .pair n2805 n2829
theorem n2830_pure : n2830.noAsk=true := by simp only [n2830,Prim.noAsk,n2805_pure,n2829_pure] <;> rfl
def n2831 : Prim := .pair n379 n2830
theorem n2831_pure : n2831.noAsk=true := by simp only [n2831,Prim.noAsk,n379_pure,n2830_pure] <;> rfl
def n2832 : Prim := .comp n1 n2831
theorem n2832_pure : n2832.noAsk=true := by simp only [n2832,Prim.noAsk,n1_pure,n2831_pure] <;> rfl
def n2833 : Prim := .pair n1275 n1865
theorem n2833_pure : n2833.noAsk=true := by simp only [n2833,Prim.noAsk,n1275_pure,n1865_pure] <;> rfl
def n2834 : Prim := .pair n379 n2833
theorem n2834_pure : n2834.noAsk=true := by simp only [n2834,Prim.noAsk,n379_pure,n2833_pure] <;> rfl
def n2835 : Prim := .comp n1 n2834
theorem n2835_pure : n2835.noAsk=true := by simp only [n2835,Prim.noAsk,n1_pure,n2834_pure] <;> rfl
def n2836 : Prim := .pair n1047 n2835
theorem n2836_pure : n2836.noAsk=true := by simp only [n2836,Prim.noAsk,n1047_pure,n2835_pure] <;> rfl
def n2837 : Prim := .pair n379 n2836
theorem n2837_pure : n2837.noAsk=true := by simp only [n2837,Prim.noAsk,n379_pure,n2836_pure] <;> rfl
def n2838 : Prim := .comp n1 n2837
theorem n2838_pure : n2838.noAsk=true := by simp only [n2838,Prim.noAsk,n1_pure,n2837_pure] <;> rfl
def n2839 : Prim := .pair n1045 n2838
theorem n2839_pure : n2839.noAsk=true := by simp only [n2839,Prim.noAsk,n1045_pure,n2838_pure] <;> rfl
def n2840 : Prim := .pair n379 n2839
theorem n2840_pure : n2840.noAsk=true := by simp only [n2840,Prim.noAsk,n379_pure,n2839_pure] <;> rfl
def n2841 : Prim := .comp n1 n2840
theorem n2841_pure : n2841.noAsk=true := by simp only [n2841,Prim.noAsk,n1_pure,n2840_pure] <;> rfl
def n2842 : Prim := .pair n1047 n2838
theorem n2842_pure : n2842.noAsk=true := by simp only [n2842,Prim.noAsk,n1047_pure,n2838_pure] <;> rfl
def n2843 : Prim := .pair n379 n2842
theorem n2843_pure : n2843.noAsk=true := by simp only [n2843,Prim.noAsk,n379_pure,n2842_pure] <;> rfl
def n2844 : Prim := .comp n1 n2843
theorem n2844_pure : n2844.noAsk=true := by simp only [n2844,Prim.noAsk,n1_pure,n2843_pure] <;> rfl
def n2845 : Prim := .pair n1041 n1151
theorem n2845_pure : n2845.noAsk=true := by simp only [n2845,Prim.noAsk,n1041_pure,n1151_pure] <;> rfl
def n2846 : Prim := .pair n110 n2845
theorem n2846_pure : n2846.noAsk=true := by simp only [n2846,Prim.noAsk,n110_pure,n2845_pure] <;> rfl
def n2847 : Prim := .comp n1 n2846
theorem n2847_pure : n2847.noAsk=true := by simp only [n2847,Prim.noAsk,n1_pure,n2846_pure] <;> rfl
def n2848 : Prim := .pair n1200 n1865
theorem n2848_pure : n2848.noAsk=true := by simp only [n2848,Prim.noAsk,n1200_pure,n1865_pure] <;> rfl
def n2849 : Prim := .pair n379 n2848
theorem n2849_pure : n2849.noAsk=true := by simp only [n2849,Prim.noAsk,n379_pure,n2848_pure] <;> rfl
def n2850 : Prim := .comp n1 n2849
theorem n2850_pure : n2850.noAsk=true := by simp only [n2850,Prim.noAsk,n1_pure,n2849_pure] <;> rfl
def n2851 : Prim := .pair n2847 n2850
theorem n2851_pure : n2851.noAsk=true := by simp only [n2851,Prim.noAsk,n2847_pure,n2850_pure] <;> rfl
def n2852 : Prim := .pair n110 n2851
theorem n2852_pure : n2852.noAsk=true := by simp only [n2852,Prim.noAsk,n110_pure,n2851_pure] <;> rfl
def n2853 : Prim := .comp n1 n2852
theorem n2853_pure : n2853.noAsk=true := by simp only [n2853,Prim.noAsk,n1_pure,n2852_pure] <;> rfl
def n2854 : Prim := .pair n1034 n2853
theorem n2854_pure : n2854.noAsk=true := by simp only [n2854,Prim.noAsk,n1034_pure,n2853_pure] <;> rfl
def n2855 : Prim := .pair n379 n2854
theorem n2855_pure : n2855.noAsk=true := by simp only [n2855,Prim.noAsk,n379_pure,n2854_pure] <;> rfl
def n2856 : Prim := .comp n1 n2855
theorem n2856_pure : n2856.noAsk=true := by simp only [n2856,Prim.noAsk,n1_pure,n2855_pure] <;> rfl
def n2857 : Prim := .pair n2844 n2856
theorem n2857_pure : n2857.noAsk=true := by simp only [n2857,Prim.noAsk,n2844_pure,n2856_pure] <;> rfl
def n2858 : Prim := .pair n110 n2857
theorem n2858_pure : n2858.noAsk=true := by simp only [n2858,Prim.noAsk,n110_pure,n2857_pure] <;> rfl
def n2859 : Prim := .comp n1 n2858
theorem n2859_pure : n2859.noAsk=true := by simp only [n2859,Prim.noAsk,n1_pure,n2858_pure] <;> rfl
def n2860 : Prim := .pair n2841 n2859
theorem n2860_pure : n2860.noAsk=true := by simp only [n2860,Prim.noAsk,n2841_pure,n2859_pure] <;> rfl
def n2861 : Prim := .pair n110 n2860
theorem n2861_pure : n2861.noAsk=true := by simp only [n2861,Prim.noAsk,n110_pure,n2860_pure] <;> rfl
def n2862 : Prim := .comp n1 n2861
theorem n2862_pure : n2862.noAsk=true := by simp only [n2862,Prim.noAsk,n1_pure,n2861_pure] <;> rfl
def n2863 : Prim := .pair n1038 n2862
theorem n2863_pure : n2863.noAsk=true := by simp only [n2863,Prim.noAsk,n1038_pure,n2862_pure] <;> rfl
def n2864 : Prim := .pair n110 n2863
theorem n2864_pure : n2864.noAsk=true := by simp only [n2864,Prim.noAsk,n110_pure,n2863_pure] <;> rfl
def n2865 : Prim := .comp n1 n2864
theorem n2865_pure : n2865.noAsk=true := by simp only [n2865,Prim.noAsk,n1_pure,n2864_pure] <;> rfl
def n2866 : Prim := .pair n2865 n1045
theorem n2866_pure : n2866.noAsk=true := by simp only [n2866,Prim.noAsk,n2865_pure,n1045_pure] <;> rfl
def n2867 : Prim := .pair n379 n2866
theorem n2867_pure : n2867.noAsk=true := by simp only [n2867,Prim.noAsk,n379_pure,n2866_pure] <;> rfl
def n2868 : Prim := .comp n1 n2867
theorem n2868_pure : n2868.noAsk=true := by simp only [n2868,Prim.noAsk,n1_pure,n2867_pure] <;> rfl
def n2869 : Prim := .pair n1038 n2868
theorem n2869_pure : n2869.noAsk=true := by simp only [n2869,Prim.noAsk,n1038_pure,n2868_pure] <;> rfl
def n2870 : Prim := .pair n114 n2869
theorem n2870_pure : n2870.noAsk=true := by simp only [n2870,Prim.noAsk,n114_pure,n2869_pure] <;> rfl
def n2871 : Prim := .comp n1 n2870
theorem n2871_pure : n2871.noAsk=true := by simp only [n2871,Prim.noAsk,n1_pure,n2870_pure] <;> rfl
def n2872 : Prim := .pair n1045 n2835
theorem n2872_pure : n2872.noAsk=true := by simp only [n2872,Prim.noAsk,n1045_pure,n2835_pure] <;> rfl
def n2873 : Prim := .pair n379 n2872
theorem n2873_pure : n2873.noAsk=true := by simp only [n2873,Prim.noAsk,n379_pure,n2872_pure] <;> rfl
def n2874 : Prim := .comp n1 n2873
theorem n2874_pure : n2874.noAsk=true := by simp only [n2874,Prim.noAsk,n1_pure,n2873_pure] <;> rfl
def n2875 : Prim := .pair n2874 n1038
theorem n2875_pure : n2875.noAsk=true := by simp only [n2875,Prim.noAsk,n2874_pure,n1038_pure] <;> rfl
def n2876 : Prim := .pair n110 n2875
theorem n2876_pure : n2876.noAsk=true := by simp only [n2876,Prim.noAsk,n110_pure,n2875_pure] <;> rfl
def n2877 : Prim := .comp n1 n2876
theorem n2877_pure : n2877.noAsk=true := by simp only [n2877,Prim.noAsk,n1_pure,n2876_pure] <;> rfl
def n2878 : Prim := .pair n1368 n2877
theorem n2878_pure : n2878.noAsk=true := by simp only [n2878,Prim.noAsk,n1368_pure,n2877_pure] <;> rfl
def n2879 : Prim := .pair n379 n2878
theorem n2879_pure : n2879.noAsk=true := by simp only [n2879,Prim.noAsk,n379_pure,n2878_pure] <;> rfl
def n2880 : Prim := .comp n1 n2879
theorem n2880_pure : n2880.noAsk=true := by simp only [n2880,Prim.noAsk,n1_pure,n2879_pure] <;> rfl
def n2881 : Prim := .pair n1038 n2874
theorem n2881_pure : n2881.noAsk=true := by simp only [n2881,Prim.noAsk,n1038_pure,n2874_pure] <;> rfl
def n2882 : Prim := .pair n110 n2881
theorem n2882_pure : n2882.noAsk=true := by simp only [n2882,Prim.noAsk,n110_pure,n2881_pure] <;> rfl
def n2883 : Prim := .comp n1 n2882
theorem n2883_pure : n2883.noAsk=true := by simp only [n2883,Prim.noAsk,n1_pure,n2882_pure] <;> rfl
def n2884 : Prim := .pair n1368 n2883
theorem n2884_pure : n2884.noAsk=true := by simp only [n2884,Prim.noAsk,n1368_pure,n2883_pure] <;> rfl
def n2885 : Prim := .pair n379 n2884
theorem n2885_pure : n2885.noAsk=true := by simp only [n2885,Prim.noAsk,n379_pure,n2884_pure] <;> rfl
def n2886 : Prim := .comp n1 n2885
theorem n2886_pure : n2886.noAsk=true := by simp only [n2886,Prim.noAsk,n1_pure,n2885_pure] <;> rfl
def n2887 : Prim := .pair n2880 n2886
theorem n2887_pure : n2887.noAsk=true := by simp only [n2887,Prim.noAsk,n2880_pure,n2886_pure] <;> rfl
def n2888 : Prim := .pair n110 n2887
theorem n2888_pure : n2888.noAsk=true := by simp only [n2888,Prim.noAsk,n110_pure,n2887_pure] <;> rfl
def n2889 : Prim := .comp n1 n2888
theorem n2889_pure : n2889.noAsk=true := by simp only [n2889,Prim.noAsk,n1_pure,n2888_pure] <;> rfl
def n2890 : Prim := .pair n1065 n2889
theorem n2890_pure : n2890.noAsk=true := by simp only [n2890,Prim.noAsk,n1065_pure,n2889_pure] <;> rfl
def n2891 : Prim := .pair n379 n2890
theorem n2891_pure : n2891.noAsk=true := by simp only [n2891,Prim.noAsk,n379_pure,n2890_pure] <;> rfl
def n2892 : Prim := .comp n1 n2891
theorem n2892_pure : n2892.noAsk=true := by simp only [n2892,Prim.noAsk,n1_pure,n2891_pure] <;> rfl
def n2893 : Prim := .pair n1056 n2892
theorem n2893_pure : n2893.noAsk=true := by simp only [n2893,Prim.noAsk,n1056_pure,n2892_pure] <;> rfl
def n2894 : Prim := .pair n379 n2893
theorem n2894_pure : n2894.noAsk=true := by simp only [n2894,Prim.noAsk,n379_pure,n2893_pure] <;> rfl
def n2895 : Prim := .comp n1 n2894
theorem n2895_pure : n2895.noAsk=true := by simp only [n2895,Prim.noAsk,n1_pure,n2894_pure] <;> rfl
def n2896 : Prim := .pair n1080 n2895
theorem n2896_pure : n2896.noAsk=true := by simp only [n2896,Prim.noAsk,n1080_pure,n2895_pure] <;> rfl
def n2897 : Prim := .pair n379 n2896
theorem n2897_pure : n2897.noAsk=true := by simp only [n2897,Prim.noAsk,n379_pure,n2896_pure] <;> rfl
def n2898 : Prim := .comp n1 n2897
theorem n2898_pure : n2898.noAsk=true := by simp only [n2898,Prim.noAsk,n1_pure,n2897_pure] <;> rfl
def n2899 : Prim := .pair n1050 n2898
theorem n2899_pure : n2899.noAsk=true := by simp only [n2899,Prim.noAsk,n1050_pure,n2898_pure] <;> rfl
def n2900 : Prim := .pair n110 n2899
theorem n2900_pure : n2900.noAsk=true := by simp only [n2900,Prim.noAsk,n110_pure,n2899_pure] <;> rfl
def n2901 : Prim := .comp n1 n2900
theorem n2901_pure : n2901.noAsk=true := by simp only [n2901,Prim.noAsk,n1_pure,n2900_pure] <;> rfl
def n2902 : Prim := .pair n2871 n2901
theorem n2902_pure : n2902.noAsk=true := by simp only [n2902,Prim.noAsk,n2871_pure,n2901_pure] <;> rfl
def n2903 : Prim := .pair n379 n2902
theorem n2903_pure : n2903.noAsk=true := by simp only [n2903,Prim.noAsk,n379_pure,n2902_pure] <;> rfl
def n2904 : Prim := .comp n1 n2903
theorem n2904_pure : n2904.noAsk=true := by simp only [n2904,Prim.noAsk,n1_pure,n2903_pure] <;> rfl
def n2905 : Prim := .pair n2838 n1151
theorem n2905_pure : n2905.noAsk=true := by simp only [n2905,Prim.noAsk,n2838_pure,n1151_pure] <;> rfl
def n2906 : Prim := .pair n110 n2905
theorem n2906_pure : n2906.noAsk=true := by simp only [n2906,Prim.noAsk,n110_pure,n2905_pure] <;> rfl
def n2907 : Prim := .comp n1 n2906
theorem n2907_pure : n2907.noAsk=true := by simp only [n2907,Prim.noAsk,n1_pure,n2906_pure] <;> rfl
def n2908 : Prim := .pair n1038 n2850
theorem n2908_pure : n2908.noAsk=true := by simp only [n2908,Prim.noAsk,n1038_pure,n2850_pure] <;> rfl
def n2909 : Prim := .pair n110 n2908
theorem n2909_pure : n2909.noAsk=true := by simp only [n2909,Prim.noAsk,n110_pure,n2908_pure] <;> rfl
def n2910 : Prim := .comp n1 n2909
theorem n2910_pure : n2910.noAsk=true := by simp only [n2910,Prim.noAsk,n1_pure,n2909_pure] <;> rfl
def n2911 : Prim := .pair n2907 n2910
theorem n2911_pure : n2911.noAsk=true := by simp only [n2911,Prim.noAsk,n2907_pure,n2910_pure] <;> rfl
def n2912 : Prim := .pair n110 n2911
theorem n2912_pure : n2912.noAsk=true := by simp only [n2912,Prim.noAsk,n110_pure,n2911_pure] <;> rfl
def n2913 : Prim := .comp n1 n2912
theorem n2913_pure : n2913.noAsk=true := by simp only [n2913,Prim.noAsk,n1_pure,n2912_pure] <;> rfl
def n2914 : Prim := .pair n1041 n2913
theorem n2914_pure : n2914.noAsk=true := by simp only [n2914,Prim.noAsk,n1041_pure,n2913_pure] <;> rfl
def n2915 : Prim := .pair n110 n2914
theorem n2915_pure : n2915.noAsk=true := by simp only [n2915,Prim.noAsk,n110_pure,n2914_pure] <;> rfl
def n2916 : Prim := .comp n1 n2915
theorem n2916_pure : n2916.noAsk=true := by simp only [n2916,Prim.noAsk,n1_pure,n2915_pure] <;> rfl
def n2917 : Prim := .pair n2916 n1045
theorem n2917_pure : n2917.noAsk=true := by simp only [n2917,Prim.noAsk,n2916_pure,n1045_pure] <;> rfl
def n2918 : Prim := .pair n379 n2917
theorem n2918_pure : n2918.noAsk=true := by simp only [n2918,Prim.noAsk,n379_pure,n2917_pure] <;> rfl
def n2919 : Prim := .comp n1 n2918
theorem n2919_pure : n2919.noAsk=true := by simp only [n2919,Prim.noAsk,n1_pure,n2918_pure] <;> rfl
def n2920 : Prim := .pair n1038 n2919
theorem n2920_pure : n2920.noAsk=true := by simp only [n2920,Prim.noAsk,n1038_pure,n2919_pure] <;> rfl
def n2921 : Prim := .pair n114 n2920
theorem n2921_pure : n2921.noAsk=true := by simp only [n2921,Prim.noAsk,n114_pure,n2920_pure] <;> rfl
def n2922 : Prim := .comp n1 n2921
theorem n2922_pure : n2922.noAsk=true := by simp only [n2922,Prim.noAsk,n1_pure,n2921_pure] <;> rfl
def n2923 : Prim := .pair n2874 n1041
theorem n2923_pure : n2923.noAsk=true := by simp only [n2923,Prim.noAsk,n2874_pure,n1041_pure] <;> rfl
def n2924 : Prim := .pair n110 n2923
theorem n2924_pure : n2924.noAsk=true := by simp only [n2924,Prim.noAsk,n110_pure,n2923_pure] <;> rfl
def n2925 : Prim := .comp n1 n2924
theorem n2925_pure : n2925.noAsk=true := by simp only [n2925,Prim.noAsk,n1_pure,n2924_pure] <;> rfl
def n2926 : Prim := .pair n1368 n2925
theorem n2926_pure : n2926.noAsk=true := by simp only [n2926,Prim.noAsk,n1368_pure,n2925_pure] <;> rfl
def n2927 : Prim := .pair n379 n2926
theorem n2927_pure : n2927.noAsk=true := by simp only [n2927,Prim.noAsk,n379_pure,n2926_pure] <;> rfl
def n2928 : Prim := .comp n1 n2927
theorem n2928_pure : n2928.noAsk=true := by simp only [n2928,Prim.noAsk,n1_pure,n2927_pure] <;> rfl
def n2929 : Prim := .pair n1041 n2874
theorem n2929_pure : n2929.noAsk=true := by simp only [n2929,Prim.noAsk,n1041_pure,n2874_pure] <;> rfl
def n2930 : Prim := .pair n110 n2929
theorem n2930_pure : n2930.noAsk=true := by simp only [n2930,Prim.noAsk,n110_pure,n2929_pure] <;> rfl
def n2931 : Prim := .comp n1 n2930
theorem n2931_pure : n2931.noAsk=true := by simp only [n2931,Prim.noAsk,n1_pure,n2930_pure] <;> rfl
def n2932 : Prim := .pair n1368 n2931
theorem n2932_pure : n2932.noAsk=true := by simp only [n2932,Prim.noAsk,n1368_pure,n2931_pure] <;> rfl
def n2933 : Prim := .pair n379 n2932
theorem n2933_pure : n2933.noAsk=true := by simp only [n2933,Prim.noAsk,n379_pure,n2932_pure] <;> rfl
def n2934 : Prim := .comp n1 n2933
theorem n2934_pure : n2934.noAsk=true := by simp only [n2934,Prim.noAsk,n1_pure,n2933_pure] <;> rfl
def n2935 : Prim := .pair n2928 n2934
theorem n2935_pure : n2935.noAsk=true := by simp only [n2935,Prim.noAsk,n2928_pure,n2934_pure] <;> rfl
def n2936 : Prim := .pair n110 n2935
theorem n2936_pure : n2936.noAsk=true := by simp only [n2936,Prim.noAsk,n110_pure,n2935_pure] <;> rfl
def n2937 : Prim := .comp n1 n2936
theorem n2937_pure : n2937.noAsk=true := by simp only [n2937,Prim.noAsk,n1_pure,n2936_pure] <;> rfl
def n2938 : Prim := .pair n1065 n2937
theorem n2938_pure : n2938.noAsk=true := by simp only [n2938,Prim.noAsk,n1065_pure,n2937_pure] <;> rfl
def n2939 : Prim := .pair n379 n2938
theorem n2939_pure : n2939.noAsk=true := by simp only [n2939,Prim.noAsk,n379_pure,n2938_pure] <;> rfl
def n2940 : Prim := .comp n1 n2939
theorem n2940_pure : n2940.noAsk=true := by simp only [n2940,Prim.noAsk,n1_pure,n2939_pure] <;> rfl
def n2941 : Prim := .pair n1056 n2940
theorem n2941_pure : n2941.noAsk=true := by simp only [n2941,Prim.noAsk,n1056_pure,n2940_pure] <;> rfl
def n2942 : Prim := .pair n379 n2941
theorem n2942_pure : n2942.noAsk=true := by simp only [n2942,Prim.noAsk,n379_pure,n2941_pure] <;> rfl
def n2943 : Prim := .comp n1 n2942
theorem n2943_pure : n2943.noAsk=true := by simp only [n2943,Prim.noAsk,n1_pure,n2942_pure] <;> rfl
def n2944 : Prim := .pair n1080 n2943
theorem n2944_pure : n2944.noAsk=true := by simp only [n2944,Prim.noAsk,n1080_pure,n2943_pure] <;> rfl
def n2945 : Prim := .pair n379 n2944
theorem n2945_pure : n2945.noAsk=true := by simp only [n2945,Prim.noAsk,n379_pure,n2944_pure] <;> rfl
def n2946 : Prim := .comp n1 n2945
theorem n2946_pure : n2946.noAsk=true := by simp only [n2946,Prim.noAsk,n1_pure,n2945_pure] <;> rfl
def n2947 : Prim := .pair n1050 n2946
theorem n2947_pure : n2947.noAsk=true := by simp only [n2947,Prim.noAsk,n1050_pure,n2946_pure] <;> rfl
def n2948 : Prim := .pair n110 n2947
theorem n2948_pure : n2948.noAsk=true := by simp only [n2948,Prim.noAsk,n110_pure,n2947_pure] <;> rfl
def n2949 : Prim := .comp n1 n2948
theorem n2949_pure : n2949.noAsk=true := by simp only [n2949,Prim.noAsk,n1_pure,n2948_pure] <;> rfl
def n2950 : Prim := .pair n2922 n2949
theorem n2950_pure : n2950.noAsk=true := by simp only [n2950,Prim.noAsk,n2922_pure,n2949_pure] <;> rfl
def n2951 : Prim := .pair n379 n2950
theorem n2951_pure : n2951.noAsk=true := by simp only [n2951,Prim.noAsk,n379_pure,n2950_pure] <;> rfl
def n2952 : Prim := .comp n1 n2951
theorem n2952_pure : n2952.noAsk=true := by simp only [n2952,Prim.noAsk,n1_pure,n2951_pure] <;> rfl
def n2953 : Prim := .pair n1151 n2850
theorem n2953_pure : n2953.noAsk=true := by simp only [n2953,Prim.noAsk,n1151_pure,n2850_pure] <;> rfl
def n2954 : Prim := .pair n110 n2953
theorem n2954_pure : n2954.noAsk=true := by simp only [n2954,Prim.noAsk,n110_pure,n2953_pure] <;> rfl
def n2955 : Prim := .comp n1 n2954
theorem n2955_pure : n2955.noAsk=true := by simp only [n2955,Prim.noAsk,n1_pure,n2954_pure] <;> rfl
def n2956 : Prim := .pair n2838 n2955
theorem n2956_pure : n2956.noAsk=true := by simp only [n2956,Prim.noAsk,n2838_pure,n2955_pure] <;> rfl
def n2957 : Prim := .pair n110 n2956
theorem n2957_pure : n2957.noAsk=true := by simp only [n2957,Prim.noAsk,n110_pure,n2956_pure] <;> rfl
def n2958 : Prim := .comp n1 n2957
theorem n2958_pure : n2958.noAsk=true := by simp only [n2958,Prim.noAsk,n1_pure,n2957_pure] <;> rfl
def n2959 : Prim := .pair n1038 n2958
theorem n2959_pure : n2959.noAsk=true := by simp only [n2959,Prim.noAsk,n1038_pure,n2958_pure] <;> rfl
def n2960 : Prim := .pair n110 n2959
theorem n2960_pure : n2960.noAsk=true := by simp only [n2960,Prim.noAsk,n110_pure,n2959_pure] <;> rfl
def n2961 : Prim := .comp n1 n2960
theorem n2961_pure : n2961.noAsk=true := by simp only [n2961,Prim.noAsk,n1_pure,n2960_pure] <;> rfl
def n2962 : Prim := .pair n2961 n1045
theorem n2962_pure : n2962.noAsk=true := by simp only [n2962,Prim.noAsk,n2961_pure,n1045_pure] <;> rfl
def n2963 : Prim := .pair n379 n2962
theorem n2963_pure : n2963.noAsk=true := by simp only [n2963,Prim.noAsk,n379_pure,n2962_pure] <;> rfl
def n2964 : Prim := .comp n1 n2963
theorem n2964_pure : n2964.noAsk=true := by simp only [n2964,Prim.noAsk,n1_pure,n2963_pure] <;> rfl
def n2965 : Prim := .pair n1038 n2964
theorem n2965_pure : n2965.noAsk=true := by simp only [n2965,Prim.noAsk,n1038_pure,n2964_pure] <;> rfl
def n2966 : Prim := .pair n114 n2965
theorem n2966_pure : n2966.noAsk=true := by simp only [n2966,Prim.noAsk,n114_pure,n2965_pure] <;> rfl
def n2967 : Prim := .comp n1 n2966
theorem n2967_pure : n2967.noAsk=true := by simp only [n2967,Prim.noAsk,n1_pure,n2966_pure] <;> rfl
def n2968 : Prim := .pair n2874 n1370
theorem n2968_pure : n2968.noAsk=true := by simp only [n2968,Prim.noAsk,n2874_pure,n1370_pure] <;> rfl
def n2969 : Prim := .pair n110 n2968
theorem n2969_pure : n2969.noAsk=true := by simp only [n2969,Prim.noAsk,n110_pure,n2968_pure] <;> rfl
def n2970 : Prim := .comp n1 n2969
theorem n2970_pure : n2970.noAsk=true := by simp only [n2970,Prim.noAsk,n1_pure,n2969_pure] <;> rfl
def n2971 : Prim := .pair n1368 n2970
theorem n2971_pure : n2971.noAsk=true := by simp only [n2971,Prim.noAsk,n1368_pure,n2970_pure] <;> rfl
def n2972 : Prim := .pair n379 n2971
theorem n2972_pure : n2972.noAsk=true := by simp only [n2972,Prim.noAsk,n379_pure,n2971_pure] <;> rfl
def n2973 : Prim := .comp n1 n2972
theorem n2973_pure : n2973.noAsk=true := by simp only [n2973,Prim.noAsk,n1_pure,n2972_pure] <;> rfl
def n2974 : Prim := .pair n1370 n2874
theorem n2974_pure : n2974.noAsk=true := by simp only [n2974,Prim.noAsk,n1370_pure,n2874_pure] <;> rfl
def n2975 : Prim := .pair n110 n2974
theorem n2975_pure : n2975.noAsk=true := by simp only [n2975,Prim.noAsk,n110_pure,n2974_pure] <;> rfl
def n2976 : Prim := .comp n1 n2975
theorem n2976_pure : n2976.noAsk=true := by simp only [n2976,Prim.noAsk,n1_pure,n2975_pure] <;> rfl
def n2977 : Prim := .pair n1368 n2976
theorem n2977_pure : n2977.noAsk=true := by simp only [n2977,Prim.noAsk,n1368_pure,n2976_pure] <;> rfl
def n2978 : Prim := .pair n379 n2977
theorem n2978_pure : n2978.noAsk=true := by simp only [n2978,Prim.noAsk,n379_pure,n2977_pure] <;> rfl
def n2979 : Prim := .comp n1 n2978
theorem n2979_pure : n2979.noAsk=true := by simp only [n2979,Prim.noAsk,n1_pure,n2978_pure] <;> rfl
def n2980 : Prim := .pair n2973 n2979
theorem n2980_pure : n2980.noAsk=true := by simp only [n2980,Prim.noAsk,n2973_pure,n2979_pure] <;> rfl
def n2981 : Prim := .pair n110 n2980
theorem n2981_pure : n2981.noAsk=true := by simp only [n2981,Prim.noAsk,n110_pure,n2980_pure] <;> rfl
def n2982 : Prim := .comp n1 n2981
theorem n2982_pure : n2982.noAsk=true := by simp only [n2982,Prim.noAsk,n1_pure,n2981_pure] <;> rfl
def n2983 : Prim := .pair n1065 n2982
theorem n2983_pure : n2983.noAsk=true := by simp only [n2983,Prim.noAsk,n1065_pure,n2982_pure] <;> rfl
def n2984 : Prim := .pair n379 n2983
theorem n2984_pure : n2984.noAsk=true := by simp only [n2984,Prim.noAsk,n379_pure,n2983_pure] <;> rfl
def n2985 : Prim := .comp n1 n2984
theorem n2985_pure : n2985.noAsk=true := by simp only [n2985,Prim.noAsk,n1_pure,n2984_pure] <;> rfl
def n2986 : Prim := .pair n1056 n2985
theorem n2986_pure : n2986.noAsk=true := by simp only [n2986,Prim.noAsk,n1056_pure,n2985_pure] <;> rfl
def n2987 : Prim := .pair n379 n2986
theorem n2987_pure : n2987.noAsk=true := by simp only [n2987,Prim.noAsk,n379_pure,n2986_pure] <;> rfl
def n2988 : Prim := .comp n1 n2987
theorem n2988_pure : n2988.noAsk=true := by simp only [n2988,Prim.noAsk,n1_pure,n2987_pure] <;> rfl
def n2989 : Prim := .pair n1080 n2988
theorem n2989_pure : n2989.noAsk=true := by simp only [n2989,Prim.noAsk,n1080_pure,n2988_pure] <;> rfl
def n2990 : Prim := .pair n379 n2989
theorem n2990_pure : n2990.noAsk=true := by simp only [n2990,Prim.noAsk,n379_pure,n2989_pure] <;> rfl
def n2991 : Prim := .comp n1 n2990
theorem n2991_pure : n2991.noAsk=true := by simp only [n2991,Prim.noAsk,n1_pure,n2990_pure] <;> rfl
def n2992 : Prim := .pair n1050 n2991
theorem n2992_pure : n2992.noAsk=true := by simp only [n2992,Prim.noAsk,n1050_pure,n2991_pure] <;> rfl
def n2993 : Prim := .pair n110 n2992
theorem n2993_pure : n2993.noAsk=true := by simp only [n2993,Prim.noAsk,n110_pure,n2992_pure] <;> rfl
def n2994 : Prim := .comp n1 n2993
theorem n2994_pure : n2994.noAsk=true := by simp only [n2994,Prim.noAsk,n1_pure,n2993_pure] <;> rfl
def n2995 : Prim := .pair n2967 n2994
theorem n2995_pure : n2995.noAsk=true := by simp only [n2995,Prim.noAsk,n2967_pure,n2994_pure] <;> rfl
def n2996 : Prim := .pair n379 n2995
theorem n2996_pure : n2996.noAsk=true := by simp only [n2996,Prim.noAsk,n379_pure,n2995_pure] <;> rfl
def n2997 : Prim := .comp n1 n2996
theorem n2997_pure : n2997.noAsk=true := by simp only [n2997,Prim.noAsk,n1_pure,n2996_pure] <;> rfl
def n2998 : Prim := .pair n1095 n2838
theorem n2998_pure : n2998.noAsk=true := by simp only [n2998,Prim.noAsk,n1095_pure,n2838_pure] <;> rfl
def n2999 : Prim := .pair n379 n2998
theorem n2999_pure : n2999.noAsk=true := by simp only [n2999,Prim.noAsk,n379_pure,n2998_pure] <;> rfl
def n3000 : Prim := .comp n1 n2999
theorem n3000_pure : n3000.noAsk=true := by simp only [n3000,Prim.noAsk,n1_pure,n2999_pure] <;> rfl
def n3001 : Prim := .pair n1148 n2838
theorem n3001_pure : n3001.noAsk=true := by simp only [n3001,Prim.noAsk,n1148_pure,n2838_pure] <;> rfl
def n3002 : Prim := .pair n379 n3001
theorem n3002_pure : n3002.noAsk=true := by simp only [n3002,Prim.noAsk,n379_pure,n3001_pure] <;> rfl
def n3003 : Prim := .comp n1 n3002
theorem n3003_pure : n3003.noAsk=true := by simp only [n3003,Prim.noAsk,n1_pure,n3002_pure] <;> rfl
def n3004 : Prim := .pair n1862 n2838
theorem n3004_pure : n3004.noAsk=true := by simp only [n3004,Prim.noAsk,n1862_pure,n2838_pure] <;> rfl
def n3005 : Prim := .pair n379 n3004
theorem n3005_pure : n3005.noAsk=true := by simp only [n3005,Prim.noAsk,n379_pure,n3004_pure] <;> rfl
def n3006 : Prim := .comp n1 n3005
theorem n3006_pure : n3006.noAsk=true := by simp only [n3006,Prim.noAsk,n1_pure,n3005_pure] <;> rfl
def n3007 : Prim := .pair n3006 n1151
theorem n3007_pure : n3007.noAsk=true := by simp only [n3007,Prim.noAsk,n3006_pure,n1151_pure] <;> rfl
def n3008 : Prim := .pair n110 n3007
theorem n3008_pure : n3008.noAsk=true := by simp only [n3008,Prim.noAsk,n110_pure,n3007_pure] <;> rfl
def n3009 : Prim := .comp n1 n3008
theorem n3009_pure : n3009.noAsk=true := by simp only [n3009,Prim.noAsk,n1_pure,n3008_pure] <;> rfl
def n3010 : Prim := .pair n3003 n3009
theorem n3010_pure : n3010.noAsk=true := by simp only [n3010,Prim.noAsk,n3003_pure,n3009_pure] <;> rfl
def n3011 : Prim := .pair n110 n3010
theorem n3011_pure : n3011.noAsk=true := by simp only [n3011,Prim.noAsk,n110_pure,n3010_pure] <;> rfl
def n3012 : Prim := .comp n1 n3011
theorem n3012_pure : n3012.noAsk=true := by simp only [n3012,Prim.noAsk,n1_pure,n3011_pure] <;> rfl
def n3013 : Prim := .pair n1427 n2838
theorem n3013_pure : n3013.noAsk=true := by simp only [n3013,Prim.noAsk,n1427_pure,n2838_pure] <;> rfl
def n3014 : Prim := .pair n379 n3013
theorem n3014_pure : n3014.noAsk=true := by simp only [n3014,Prim.noAsk,n379_pure,n3013_pure] <;> rfl
def n3015 : Prim := .comp n1 n3014
theorem n3015_pure : n3015.noAsk=true := by simp only [n3015,Prim.noAsk,n1_pure,n3014_pure] <;> rfl
def n3016 : Prim := .pair n1034 n3006
theorem n3016_pure : n3016.noAsk=true := by simp only [n3016,Prim.noAsk,n1034_pure,n3006_pure] <;> rfl
def n3017 : Prim := .pair n379 n3016
theorem n3017_pure : n3017.noAsk=true := by simp only [n3017,Prim.noAsk,n379_pure,n3016_pure] <;> rfl
def n3018 : Prim := .comp n1 n3017
theorem n3018_pure : n3018.noAsk=true := by simp only [n3018,Prim.noAsk,n1_pure,n3017_pure] <;> rfl
def n3019 : Prim := .pair n3015 n3018
theorem n3019_pure : n3019.noAsk=true := by simp only [n3019,Prim.noAsk,n3015_pure,n3018_pure] <;> rfl
def n3020 : Prim := .pair n110 n3019
theorem n3020_pure : n3020.noAsk=true := by simp only [n3020,Prim.noAsk,n110_pure,n3019_pure] <;> rfl
def n3021 : Prim := .comp n1 n3020
theorem n3021_pure : n3021.noAsk=true := by simp only [n3021,Prim.noAsk,n1_pure,n3020_pure] <;> rfl
def n3022 : Prim := .pair n3003 n3021
theorem n3022_pure : n3022.noAsk=true := by simp only [n3022,Prim.noAsk,n3003_pure,n3021_pure] <;> rfl
def n3023 : Prim := .pair n110 n3022
theorem n3023_pure : n3023.noAsk=true := by simp only [n3023,Prim.noAsk,n110_pure,n3022_pure] <;> rfl
def n3024 : Prim := .comp n1 n3023
theorem n3024_pure : n3024.noAsk=true := by simp only [n3024,Prim.noAsk,n1_pure,n3023_pure] <;> rfl
def n3025 : Prim := .pair n3000 n3024
theorem n3025_pure : n3025.noAsk=true := by simp only [n3025,Prim.noAsk,n3000_pure,n3024_pure] <;> rfl
def n3026 : Prim := .pair n110 n3025
theorem n3026_pure : n3026.noAsk=true := by simp only [n3026,Prim.noAsk,n110_pure,n3025_pure] <;> rfl
def n3027 : Prim := .comp n1 n3026
theorem n3027_pure : n3027.noAsk=true := by simp only [n3027,Prim.noAsk,n1_pure,n3026_pure] <;> rfl
def n3028 : Prim := .pair n1829 n3027
theorem n3028_pure : n3028.noAsk=true := by simp only [n3028,Prim.noAsk,n1829_pure,n3027_pure] <;> rfl
def n3029 : Prim := .pair n110 n3028
theorem n3029_pure : n3029.noAsk=true := by simp only [n3029,Prim.noAsk,n110_pure,n3028_pure] <;> rfl
def n3030 : Prim := .comp n1 n3029
theorem n3030_pure : n3030.noAsk=true := by simp only [n3030,Prim.noAsk,n1_pure,n3029_pure] <;> rfl
def n3031 : Prim := .pair n3030 n2850
theorem n3031_pure : n3031.noAsk=true := by simp only [n3031,Prim.noAsk,n3030_pure,n2850_pure] <;> rfl
def n3032 : Prim := .pair n110 n3031
theorem n3032_pure : n3032.noAsk=true := by simp only [n3032,Prim.noAsk,n110_pure,n3031_pure] <;> rfl
def n3033 : Prim := .comp n1 n3032
theorem n3033_pure : n3033.noAsk=true := by simp only [n3033,Prim.noAsk,n1_pure,n3032_pure] <;> rfl
def n3034 : Prim := .pair n1034 n3033
theorem n3034_pure : n3034.noAsk=true := by simp only [n3034,Prim.noAsk,n1034_pure,n3033_pure] <;> rfl
def n3035 : Prim := .pair n379 n3034
theorem n3035_pure : n3035.noAsk=true := by simp only [n3035,Prim.noAsk,n379_pure,n3034_pure] <;> rfl
def n3036 : Prim := .comp n1 n3035
theorem n3036_pure : n3036.noAsk=true := by simp only [n3036,Prim.noAsk,n1_pure,n3035_pure] <;> rfl
def n3037 : Prim := .pair n3012 n3036
theorem n3037_pure : n3037.noAsk=true := by simp only [n3037,Prim.noAsk,n3012_pure,n3036_pure] <;> rfl
def n3038 : Prim := .pair n110 n3037
theorem n3038_pure : n3038.noAsk=true := by simp only [n3038,Prim.noAsk,n110_pure,n3037_pure] <;> rfl
def n3039 : Prim := .comp n1 n3038
theorem n3039_pure : n3039.noAsk=true := by simp only [n3039,Prim.noAsk,n1_pure,n3038_pure] <;> rfl
def n3040 : Prim := .pair n3000 n3039
theorem n3040_pure : n3040.noAsk=true := by simp only [n3040,Prim.noAsk,n3000_pure,n3039_pure] <;> rfl
def n3041 : Prim := .pair n110 n3040
theorem n3041_pure : n3041.noAsk=true := by simp only [n3041,Prim.noAsk,n110_pure,n3040_pure] <;> rfl
def n3042 : Prim := .comp n1 n3041
theorem n3042_pure : n3042.noAsk=true := by simp only [n3042,Prim.noAsk,n1_pure,n3041_pure] <;> rfl
def n3043 : Prim := .pair n1038 n3042
theorem n3043_pure : n3043.noAsk=true := by simp only [n3043,Prim.noAsk,n1038_pure,n3042_pure] <;> rfl
def n3044 : Prim := .pair n110 n3043
theorem n3044_pure : n3044.noAsk=true := by simp only [n3044,Prim.noAsk,n110_pure,n3043_pure] <;> rfl
def n3045 : Prim := .comp n1 n3044
theorem n3045_pure : n3045.noAsk=true := by simp only [n3045,Prim.noAsk,n1_pure,n3044_pure] <;> rfl
def n3046 : Prim := .pair n3045 n1045
theorem n3046_pure : n3046.noAsk=true := by simp only [n3046,Prim.noAsk,n3045_pure,n1045_pure] <;> rfl
def n3047 : Prim := .pair n379 n3046
theorem n3047_pure : n3047.noAsk=true := by simp only [n3047,Prim.noAsk,n379_pure,n3046_pure] <;> rfl
def n3048 : Prim := .comp n1 n3047
theorem n3048_pure : n3048.noAsk=true := by simp only [n3048,Prim.noAsk,n1_pure,n3047_pure] <;> rfl
def n3049 : Prim := .pair n1038 n3048
theorem n3049_pure : n3049.noAsk=true := by simp only [n3049,Prim.noAsk,n1038_pure,n3048_pure] <;> rfl
def n3050 : Prim := .pair n114 n3049
theorem n3050_pure : n3050.noAsk=true := by simp only [n3050,Prim.noAsk,n114_pure,n3049_pure] <;> rfl
def n3051 : Prim := .comp n1 n3050
theorem n3051_pure : n3051.noAsk=true := by simp only [n3051,Prim.noAsk,n1_pure,n3050_pure] <;> rfl
def n3052 : Prim := .pair n3015 n3006
theorem n3052_pure : n3052.noAsk=true := by simp only [n3052,Prim.noAsk,n3015_pure,n3006_pure] <;> rfl
def n3053 : Prim := .pair n110 n3052
theorem n3053_pure : n3053.noAsk=true := by simp only [n3053,Prim.noAsk,n110_pure,n3052_pure] <;> rfl
def n3054 : Prim := .comp n1 n3053
theorem n3054_pure : n3054.noAsk=true := by simp only [n3054,Prim.noAsk,n1_pure,n3053_pure] <;> rfl
def n3055 : Prim := .pair n1368 n3054
theorem n3055_pure : n3055.noAsk=true := by simp only [n3055,Prim.noAsk,n1368_pure,n3054_pure] <;> rfl
def n3056 : Prim := .pair n379 n3055
theorem n3056_pure : n3056.noAsk=true := by simp only [n3056,Prim.noAsk,n379_pure,n3055_pure] <;> rfl
def n3057 : Prim := .comp n1 n3056
theorem n3057_pure : n3057.noAsk=true := by simp only [n3057,Prim.noAsk,n1_pure,n3056_pure] <;> rfl
def n3058 : Prim := .pair n1080 n3057
theorem n3058_pure : n3058.noAsk=true := by simp only [n3058,Prim.noAsk,n1080_pure,n3057_pure] <;> rfl
def n3059 : Prim := .pair n379 n3058
theorem n3059_pure : n3059.noAsk=true := by simp only [n3059,Prim.noAsk,n379_pure,n3058_pure] <;> rfl
def n3060 : Prim := .comp n1 n3059
theorem n3060_pure : n3060.noAsk=true := by simp only [n3060,Prim.noAsk,n1_pure,n3059_pure] <;> rfl
def n3061 : Prim := .pair n1080 n3060
theorem n3061_pure : n3061.noAsk=true := by simp only [n3061,Prim.noAsk,n1080_pure,n3060_pure] <;> rfl
def n3062 : Prim := .pair n379 n3061
theorem n3062_pure : n3062.noAsk=true := by simp only [n3062,Prim.noAsk,n379_pure,n3061_pure] <;> rfl
def n3063 : Prim := .comp n1 n3062
theorem n3063_pure : n3063.noAsk=true := by simp only [n3063,Prim.noAsk,n1_pure,n3062_pure] <;> rfl
def n3064 : Prim := .pair n1050 n3063
theorem n3064_pure : n3064.noAsk=true := by simp only [n3064,Prim.noAsk,n1050_pure,n3063_pure] <;> rfl
def n3065 : Prim := .pair n110 n3064
theorem n3065_pure : n3065.noAsk=true := by simp only [n3065,Prim.noAsk,n110_pure,n3064_pure] <;> rfl
def n3066 : Prim := .comp n1 n3065
theorem n3066_pure : n3066.noAsk=true := by simp only [n3066,Prim.noAsk,n1_pure,n3065_pure] <;> rfl
def n3067 : Prim := .pair n3051 n3066
theorem n3067_pure : n3067.noAsk=true := by simp only [n3067,Prim.noAsk,n3051_pure,n3066_pure] <;> rfl
def n3068 : Prim := .pair n379 n3067
theorem n3068_pure : n3068.noAsk=true := by simp only [n3068,Prim.noAsk,n379_pure,n3067_pure] <;> rfl
def n3069 : Prim := .comp n1 n3068
theorem n3069_pure : n3069.noAsk=true := by simp only [n3069,Prim.noAsk,n1_pure,n3068_pure] <;> rfl
def n3070 : Prim := .pair n1151 n2910
theorem n3070_pure : n3070.noAsk=true := by simp only [n3070,Prim.noAsk,n1151_pure,n2910_pure] <;> rfl
def n3071 : Prim := .pair n110 n3070
theorem n3071_pure : n3071.noAsk=true := by simp only [n3071,Prim.noAsk,n110_pure,n3070_pure] <;> rfl
def n3072 : Prim := .comp n1 n3071
theorem n3072_pure : n3072.noAsk=true := by simp only [n3072,Prim.noAsk,n1_pure,n3071_pure] <;> rfl
def n3073 : Prim := .pair n1041 n3072
theorem n3073_pure : n3073.noAsk=true := by simp only [n3073,Prim.noAsk,n1041_pure,n3072_pure] <;> rfl
def n3074 : Prim := .pair n110 n3073
theorem n3074_pure : n3074.noAsk=true := by simp only [n3074,Prim.noAsk,n110_pure,n3073_pure] <;> rfl
def n3075 : Prim := .comp n1 n3074
theorem n3075_pure : n3075.noAsk=true := by simp only [n3075,Prim.noAsk,n1_pure,n3074_pure] <;> rfl
def n3076 : Prim := .pair n3075 n1045
theorem n3076_pure : n3076.noAsk=true := by simp only [n3076,Prim.noAsk,n3075_pure,n1045_pure] <;> rfl
def n3077 : Prim := .pair n379 n3076
theorem n3077_pure : n3077.noAsk=true := by simp only [n3077,Prim.noAsk,n379_pure,n3076_pure] <;> rfl
def n3078 : Prim := .comp n1 n3077
theorem n3078_pure : n3078.noAsk=true := by simp only [n3078,Prim.noAsk,n1_pure,n3077_pure] <;> rfl
def n3079 : Prim := .pair n1038 n3078
theorem n3079_pure : n3079.noAsk=true := by simp only [n3079,Prim.noAsk,n1038_pure,n3078_pure] <;> rfl
def n3080 : Prim := .pair n114 n3079
theorem n3080_pure : n3080.noAsk=true := by simp only [n3080,Prim.noAsk,n114_pure,n3079_pure] <;> rfl
def n3081 : Prim := .comp n1 n3080
theorem n3081_pure : n3081.noAsk=true := by simp only [n3081,Prim.noAsk,n1_pure,n3080_pure] <;> rfl
def n3082 : Prim := .pair n1056 n3060
theorem n3082_pure : n3082.noAsk=true := by simp only [n3082,Prim.noAsk,n1056_pure,n3060_pure] <;> rfl
def n3083 : Prim := .pair n379 n3082
theorem n3083_pure : n3083.noAsk=true := by simp only [n3083,Prim.noAsk,n379_pure,n3082_pure] <;> rfl
def n3084 : Prim := .comp n1 n3083
theorem n3084_pure : n3084.noAsk=true := by simp only [n3084,Prim.noAsk,n1_pure,n3083_pure] <;> rfl
def n3085 : Prim := .pair n1080 n3084
theorem n3085_pure : n3085.noAsk=true := by simp only [n3085,Prim.noAsk,n1080_pure,n3084_pure] <;> rfl
def n3086 : Prim := .pair n379 n3085
theorem n3086_pure : n3086.noAsk=true := by simp only [n3086,Prim.noAsk,n379_pure,n3085_pure] <;> rfl
def n3087 : Prim := .comp n1 n3086
theorem n3087_pure : n3087.noAsk=true := by simp only [n3087,Prim.noAsk,n1_pure,n3086_pure] <;> rfl
def n3088 : Prim := .pair n1050 n3087
theorem n3088_pure : n3088.noAsk=true := by simp only [n3088,Prim.noAsk,n1050_pure,n3087_pure] <;> rfl
def n3089 : Prim := .pair n110 n3088
theorem n3089_pure : n3089.noAsk=true := by simp only [n3089,Prim.noAsk,n110_pure,n3088_pure] <;> rfl
def n3090 : Prim := .comp n1 n3089
theorem n3090_pure : n3090.noAsk=true := by simp only [n3090,Prim.noAsk,n1_pure,n3089_pure] <;> rfl
def n3091 : Prim := .pair n3081 n3090
theorem n3091_pure : n3091.noAsk=true := by simp only [n3091,Prim.noAsk,n3081_pure,n3090_pure] <;> rfl
def n3092 : Prim := .pair n379 n3091
theorem n3092_pure : n3092.noAsk=true := by simp only [n3092,Prim.noAsk,n379_pure,n3091_pure] <;> rfl
def n3093 : Prim := .comp n1 n3092
theorem n3093_pure : n3093.noAsk=true := by simp only [n3093,Prim.noAsk,n1_pure,n3092_pure] <;> rfl
def n3094 : Prim := .pair n3069 n3093
theorem n3094_pure : n3094.noAsk=true := by simp only [n3094,Prim.noAsk,n3069_pure,n3093_pure] <;> rfl
def n3095 : Prim := .pair n110 n3094
theorem n3095_pure : n3095.noAsk=true := by simp only [n3095,Prim.noAsk,n110_pure,n3094_pure] <;> rfl
def n3096 : Prim := .comp n1 n3095
theorem n3096_pure : n3096.noAsk=true := by simp only [n3096,Prim.noAsk,n1_pure,n3095_pure] <;> rfl
def n3097 : Prim := .pair n1065 n3096
theorem n3097_pure : n3097.noAsk=true := by simp only [n3097,Prim.noAsk,n1065_pure,n3096_pure] <;> rfl
def n3098 : Prim := .pair n379 n3097
theorem n3098_pure : n3098.noAsk=true := by simp only [n3098,Prim.noAsk,n379_pure,n3097_pure] <;> rfl
def n3099 : Prim := .comp n1 n3098
theorem n3099_pure : n3099.noAsk=true := by simp only [n3099,Prim.noAsk,n1_pure,n3098_pure] <;> rfl
def n3100 : Prim := .pair n3099 n1045
theorem n3100_pure : n3100.noAsk=true := by simp only [n3100,Prim.noAsk,n3099_pure,n1045_pure] <;> rfl
def n3101 : Prim := .pair n379 n3100
theorem n3101_pure : n3101.noAsk=true := by simp only [n3101,Prim.noAsk,n379_pure,n3100_pure] <;> rfl
def n3102 : Prim := .comp n1 n3101
theorem n3102_pure : n3102.noAsk=true := by simp only [n3102,Prim.noAsk,n1_pure,n3101_pure] <;> rfl
def n3103 : Prim := .pair n1038 n3102
theorem n3103_pure : n3103.noAsk=true := by simp only [n3103,Prim.noAsk,n1038_pure,n3102_pure] <;> rfl
def n3104 : Prim := .pair n114 n3103
theorem n3104_pure : n3104.noAsk=true := by simp only [n3104,Prim.noAsk,n114_pure,n3103_pure] <;> rfl
def n3105 : Prim := .comp n1 n3104
theorem n3105_pure : n3105.noAsk=true := by simp only [n3105,Prim.noAsk,n1_pure,n3104_pure] <;> rfl
def n3106 : Prim := .pair n2874 n1829
theorem n3106_pure : n3106.noAsk=true := by simp only [n3106,Prim.noAsk,n2874_pure,n1829_pure] <;> rfl
def n3107 : Prim := .pair n110 n3106
theorem n3107_pure : n3107.noAsk=true := by simp only [n3107,Prim.noAsk,n110_pure,n3106_pure] <;> rfl
def n3108 : Prim := .comp n1 n3107
theorem n3108_pure : n3108.noAsk=true := by simp only [n3108,Prim.noAsk,n1_pure,n3107_pure] <;> rfl
def n3109 : Prim := .pair n1368 n3108
theorem n3109_pure : n3109.noAsk=true := by simp only [n3109,Prim.noAsk,n1368_pure,n3108_pure] <;> rfl
def n3110 : Prim := .pair n379 n3109
theorem n3110_pure : n3110.noAsk=true := by simp only [n3110,Prim.noAsk,n379_pure,n3109_pure] <;> rfl
def n3111 : Prim := .comp n1 n3110
theorem n3111_pure : n3111.noAsk=true := by simp only [n3111,Prim.noAsk,n1_pure,n3110_pure] <;> rfl
def n3112 : Prim := .pair n1829 n2874
theorem n3112_pure : n3112.noAsk=true := by simp only [n3112,Prim.noAsk,n1829_pure,n2874_pure] <;> rfl
def n3113 : Prim := .pair n110 n3112
theorem n3113_pure : n3113.noAsk=true := by simp only [n3113,Prim.noAsk,n110_pure,n3112_pure] <;> rfl
def n3114 : Prim := .comp n1 n3113
theorem n3114_pure : n3114.noAsk=true := by simp only [n3114,Prim.noAsk,n1_pure,n3113_pure] <;> rfl
def n3115 : Prim := .pair n1368 n3114
theorem n3115_pure : n3115.noAsk=true := by simp only [n3115,Prim.noAsk,n1368_pure,n3114_pure] <;> rfl
def n3116 : Prim := .pair n379 n3115
theorem n3116_pure : n3116.noAsk=true := by simp only [n3116,Prim.noAsk,n379_pure,n3115_pure] <;> rfl
def n3117 : Prim := .comp n1 n3116
theorem n3117_pure : n3117.noAsk=true := by simp only [n3117,Prim.noAsk,n1_pure,n3116_pure] <;> rfl
def n3118 : Prim := .pair n3111 n3117
theorem n3118_pure : n3118.noAsk=true := by simp only [n3118,Prim.noAsk,n3111_pure,n3117_pure] <;> rfl
def n3119 : Prim := .pair n110 n3118
theorem n3119_pure : n3119.noAsk=true := by simp only [n3119,Prim.noAsk,n110_pure,n3118_pure] <;> rfl
def n3120 : Prim := .comp n1 n3119
theorem n3120_pure : n3120.noAsk=true := by simp only [n3120,Prim.noAsk,n1_pure,n3119_pure] <;> rfl
def n3121 : Prim := .pair n1065 n3120
theorem n3121_pure : n3121.noAsk=true := by simp only [n3121,Prim.noAsk,n1065_pure,n3120_pure] <;> rfl
def n3122 : Prim := .pair n379 n3121
theorem n3122_pure : n3122.noAsk=true := by simp only [n3122,Prim.noAsk,n379_pure,n3121_pure] <;> rfl
def n3123 : Prim := .comp n1 n3122
theorem n3123_pure : n3123.noAsk=true := by simp only [n3123,Prim.noAsk,n1_pure,n3122_pure] <;> rfl
def n3124 : Prim := .pair n1056 n3123
theorem n3124_pure : n3124.noAsk=true := by simp only [n3124,Prim.noAsk,n1056_pure,n3123_pure] <;> rfl
def n3125 : Prim := .pair n379 n3124
theorem n3125_pure : n3125.noAsk=true := by simp only [n3125,Prim.noAsk,n379_pure,n3124_pure] <;> rfl
def n3126 : Prim := .comp n1 n3125
theorem n3126_pure : n3126.noAsk=true := by simp only [n3126,Prim.noAsk,n1_pure,n3125_pure] <;> rfl
def n3127 : Prim := .pair n1080 n3126
theorem n3127_pure : n3127.noAsk=true := by simp only [n3127,Prim.noAsk,n1080_pure,n3126_pure] <;> rfl
def n3128 : Prim := .pair n379 n3127
theorem n3128_pure : n3128.noAsk=true := by simp only [n3128,Prim.noAsk,n379_pure,n3127_pure] <;> rfl
def n3129 : Prim := .comp n1 n3128
theorem n3129_pure : n3129.noAsk=true := by simp only [n3129,Prim.noAsk,n1_pure,n3128_pure] <;> rfl
def n3130 : Prim := .pair n1050 n3129
theorem n3130_pure : n3130.noAsk=true := by simp only [n3130,Prim.noAsk,n1050_pure,n3129_pure] <;> rfl
def n3131 : Prim := .pair n110 n3130
theorem n3131_pure : n3131.noAsk=true := by simp only [n3131,Prim.noAsk,n110_pure,n3130_pure] <;> rfl
def n3132 : Prim := .comp n1 n3131
theorem n3132_pure : n3132.noAsk=true := by simp only [n3132,Prim.noAsk,n1_pure,n3131_pure] <;> rfl
def n3133 : Prim := .pair n3105 n3132
theorem n3133_pure : n3133.noAsk=true := by simp only [n3133,Prim.noAsk,n3105_pure,n3132_pure] <;> rfl
def n3134 : Prim := .pair n379 n3133
theorem n3134_pure : n3134.noAsk=true := by simp only [n3134,Prim.noAsk,n379_pure,n3133_pure] <;> rfl
def n3135 : Prim := .comp n1 n3134
theorem n3135_pure : n3135.noAsk=true := by simp only [n3135,Prim.noAsk,n1_pure,n3134_pure] <;> rfl
def n3136 : Prim := .pair n1086 n2838
theorem n3136_pure : n3136.noAsk=true := by simp only [n3136,Prim.noAsk,n1086_pure,n2838_pure] <;> rfl
def n3137 : Prim := .pair n379 n3136
theorem n3137_pure : n3137.noAsk=true := by simp only [n3137,Prim.noAsk,n379_pure,n3136_pure] <;> rfl
def n3138 : Prim := .comp n1 n3137
theorem n3138_pure : n3138.noAsk=true := by simp only [n3138,Prim.noAsk,n1_pure,n3137_pure] <;> rfl
def n3139 : Prim := .pair n3138 n2910
theorem n3139_pure : n3139.noAsk=true := by simp only [n3139,Prim.noAsk,n3138_pure,n2910_pure] <;> rfl
def n3140 : Prim := .pair n110 n3139
theorem n3140_pure : n3140.noAsk=true := by simp only [n3140,Prim.noAsk,n110_pure,n3139_pure] <;> rfl
def n3141 : Prim := .comp n1 n3140
theorem n3141_pure : n3141.noAsk=true := by simp only [n3141,Prim.noAsk,n1_pure,n3140_pure] <;> rfl
def n3142 : Prim := .pair n1041 n3141
theorem n3142_pure : n3142.noAsk=true := by simp only [n3142,Prim.noAsk,n1041_pure,n3141_pure] <;> rfl
def n3143 : Prim := .pair n110 n3142
theorem n3143_pure : n3143.noAsk=true := by simp only [n3143,Prim.noAsk,n110_pure,n3142_pure] <;> rfl
def n3144 : Prim := .comp n1 n3143
theorem n3144_pure : n3144.noAsk=true := by simp only [n3144,Prim.noAsk,n1_pure,n3143_pure] <;> rfl
def n3145 : Prim := .pair n3144 n1045
theorem n3145_pure : n3145.noAsk=true := by simp only [n3145,Prim.noAsk,n3144_pure,n1045_pure] <;> rfl
def n3146 : Prim := .pair n379 n3145
theorem n3146_pure : n3146.noAsk=true := by simp only [n3146,Prim.noAsk,n379_pure,n3145_pure] <;> rfl
def n3147 : Prim := .comp n1 n3146
theorem n3147_pure : n3147.noAsk=true := by simp only [n3147,Prim.noAsk,n1_pure,n3146_pure] <;> rfl
def n3148 : Prim := .pair n1038 n3147
theorem n3148_pure : n3148.noAsk=true := by simp only [n3148,Prim.noAsk,n1038_pure,n3147_pure] <;> rfl
def n3149 : Prim := .pair n114 n3148
theorem n3149_pure : n3149.noAsk=true := by simp only [n3149,Prim.noAsk,n114_pure,n3148_pure] <;> rfl
def n3150 : Prim := .comp n1 n3149
theorem n3150_pure : n3150.noAsk=true := by simp only [n3150,Prim.noAsk,n1_pure,n3149_pure] <;> rfl
def n3151 : Prim := .pair n1151 n1038
theorem n3151_pure : n3151.noAsk=true := by simp only [n3151,Prim.noAsk,n1151_pure,n1038_pure] <;> rfl
def n3152 : Prim := .pair n110 n3151
theorem n3152_pure : n3152.noAsk=true := by simp only [n3152,Prim.noAsk,n110_pure,n3151_pure] <;> rfl
def n3153 : Prim := .comp n1 n3152
theorem n3153_pure : n3153.noAsk=true := by simp only [n3153,Prim.noAsk,n1_pure,n3152_pure] <;> rfl
def n3154 : Prim := .pair n1368 n3153
theorem n3154_pure : n3154.noAsk=true := by simp only [n3154,Prim.noAsk,n1368_pure,n3153_pure] <;> rfl
def n3155 : Prim := .pair n379 n3154
theorem n3155_pure : n3155.noAsk=true := by simp only [n3155,Prim.noAsk,n379_pure,n3154_pure] <;> rfl
def n3156 : Prim := .comp n1 n3155
theorem n3156_pure : n3156.noAsk=true := by simp only [n3156,Prim.noAsk,n1_pure,n3155_pure] <;> rfl
def n3157 : Prim := .pair n1038 n1151
theorem n3157_pure : n3157.noAsk=true := by simp only [n3157,Prim.noAsk,n1038_pure,n1151_pure] <;> rfl
def n3158 : Prim := .pair n110 n3157
theorem n3158_pure : n3158.noAsk=true := by simp only [n3158,Prim.noAsk,n110_pure,n3157_pure] <;> rfl
def n3159 : Prim := .comp n1 n3158
theorem n3159_pure : n3159.noAsk=true := by simp only [n3159,Prim.noAsk,n1_pure,n3158_pure] <;> rfl
def n3160 : Prim := .pair n1368 n3159
theorem n3160_pure : n3160.noAsk=true := by simp only [n3160,Prim.noAsk,n1368_pure,n3159_pure] <;> rfl
def n3161 : Prim := .pair n379 n3160
theorem n3161_pure : n3161.noAsk=true := by simp only [n3161,Prim.noAsk,n379_pure,n3160_pure] <;> rfl
def n3162 : Prim := .comp n1 n3161
theorem n3162_pure : n3162.noAsk=true := by simp only [n3162,Prim.noAsk,n1_pure,n3161_pure] <;> rfl
def n3163 : Prim := .pair n3156 n3162
theorem n3163_pure : n3163.noAsk=true := by simp only [n3163,Prim.noAsk,n3156_pure,n3162_pure] <;> rfl
def n3164 : Prim := .pair n110 n3163
theorem n3164_pure : n3164.noAsk=true := by simp only [n3164,Prim.noAsk,n110_pure,n3163_pure] <;> rfl
def n3165 : Prim := .comp n1 n3164
theorem n3165_pure : n3165.noAsk=true := by simp only [n3165,Prim.noAsk,n1_pure,n3164_pure] <;> rfl
def n3166 : Prim := .pair n1065 n3165
theorem n3166_pure : n3166.noAsk=true := by simp only [n3166,Prim.noAsk,n1065_pure,n3165_pure] <;> rfl
def n3167 : Prim := .pair n379 n3166
theorem n3167_pure : n3167.noAsk=true := by simp only [n3167,Prim.noAsk,n379_pure,n3166_pure] <;> rfl
def n3168 : Prim := .comp n1 n3167
theorem n3168_pure : n3168.noAsk=true := by simp only [n3168,Prim.noAsk,n1_pure,n3167_pure] <;> rfl
def n3169 : Prim := .pair n1056 n3168
theorem n3169_pure : n3169.noAsk=true := by simp only [n3169,Prim.noAsk,n1056_pure,n3168_pure] <;> rfl
def n3170 : Prim := .pair n379 n3169
theorem n3170_pure : n3170.noAsk=true := by simp only [n3170,Prim.noAsk,n379_pure,n3169_pure] <;> rfl
def n3171 : Prim := .comp n1 n3170
theorem n3171_pure : n3171.noAsk=true := by simp only [n3171,Prim.noAsk,n1_pure,n3170_pure] <;> rfl
def n3172 : Prim := .pair n1080 n3171
theorem n3172_pure : n3172.noAsk=true := by simp only [n3172,Prim.noAsk,n1080_pure,n3171_pure] <;> rfl
def n3173 : Prim := .pair n379 n3172
theorem n3173_pure : n3173.noAsk=true := by simp only [n3173,Prim.noAsk,n379_pure,n3172_pure] <;> rfl
def n3174 : Prim := .comp n1 n3173
theorem n3174_pure : n3174.noAsk=true := by simp only [n3174,Prim.noAsk,n1_pure,n3173_pure] <;> rfl
def n3175 : Prim := .pair n1050 n3174
theorem n3175_pure : n3175.noAsk=true := by simp only [n3175,Prim.noAsk,n1050_pure,n3174_pure] <;> rfl
def n3176 : Prim := .pair n110 n3175
theorem n3176_pure : n3176.noAsk=true := by simp only [n3176,Prim.noAsk,n110_pure,n3175_pure] <;> rfl
def n3177 : Prim := .comp n1 n3176
theorem n3177_pure : n3177.noAsk=true := by simp only [n3177,Prim.noAsk,n1_pure,n3176_pure] <;> rfl
def n3178 : Prim := .pair n3150 n3177
theorem n3178_pure : n3178.noAsk=true := by simp only [n3178,Prim.noAsk,n3150_pure,n3177_pure] <;> rfl
def n3179 : Prim := .pair n379 n3178
theorem n3179_pure : n3179.noAsk=true := by simp only [n3179,Prim.noAsk,n379_pure,n3178_pure] <;> rfl
def n3180 : Prim := .comp n1 n3179
theorem n3180_pure : n3180.noAsk=true := by simp only [n3180,Prim.noAsk,n1_pure,n3179_pure] <;> rfl
def n3181 : Prim := .pair n1034 n3138
theorem n3181_pure : n3181.noAsk=true := by simp only [n3181,Prim.noAsk,n1034_pure,n3138_pure] <;> rfl
def n3182 : Prim := .pair n379 n3181
theorem n3182_pure : n3182.noAsk=true := by simp only [n3182,Prim.noAsk,n379_pure,n3181_pure] <;> rfl
def n3183 : Prim := .comp n1 n3182
theorem n3183_pure : n3183.noAsk=true := by simp only [n3183,Prim.noAsk,n1_pure,n3182_pure] <;> rfl
def n3184 : Prim := .pair n3003 n3183
theorem n3184_pure : n3184.noAsk=true := by simp only [n3184,Prim.noAsk,n3003_pure,n3183_pure] <;> rfl
def n3185 : Prim := .pair n110 n3184
theorem n3185_pure : n3185.noAsk=true := by simp only [n3185,Prim.noAsk,n110_pure,n3184_pure] <;> rfl
def n3186 : Prim := .comp n1 n3185
theorem n3186_pure : n3186.noAsk=true := by simp only [n3186,Prim.noAsk,n1_pure,n3185_pure] <;> rfl
def n3187 : Prim := .pair n3000 n3186
theorem n3187_pure : n3187.noAsk=true := by simp only [n3187,Prim.noAsk,n3000_pure,n3186_pure] <;> rfl
def n3188 : Prim := .pair n110 n3187
theorem n3188_pure : n3188.noAsk=true := by simp only [n3188,Prim.noAsk,n110_pure,n3187_pure] <;> rfl
def n3189 : Prim := .comp n1 n3188
theorem n3189_pure : n3189.noAsk=true := by simp only [n3189,Prim.noAsk,n1_pure,n3188_pure] <;> rfl
def n3190 : Prim := .pair n1640 n3189
theorem n3190_pure : n3190.noAsk=true := by simp only [n3190,Prim.noAsk,n1640_pure,n3189_pure] <;> rfl
def n3191 : Prim := .pair n110 n3190
theorem n3191_pure : n3191.noAsk=true := by simp only [n3191,Prim.noAsk,n110_pure,n3190_pure] <;> rfl
def n3192 : Prim := .comp n1 n3191
theorem n3192_pure : n3192.noAsk=true := by simp only [n3192,Prim.noAsk,n1_pure,n3191_pure] <;> rfl
def n3193 : Prim := .pair n3192 n2850
theorem n3193_pure : n3193.noAsk=true := by simp only [n3193,Prim.noAsk,n3192_pure,n2850_pure] <;> rfl
def n3194 : Prim := .pair n110 n3193
theorem n3194_pure : n3194.noAsk=true := by simp only [n3194,Prim.noAsk,n110_pure,n3193_pure] <;> rfl
def n3195 : Prim := .comp n1 n3194
theorem n3195_pure : n3195.noAsk=true := by simp only [n3195,Prim.noAsk,n1_pure,n3194_pure] <;> rfl
def n3196 : Prim := .pair n1034 n3195
theorem n3196_pure : n3196.noAsk=true := by simp only [n3196,Prim.noAsk,n1034_pure,n3195_pure] <;> rfl
def n3197 : Prim := .pair n379 n3196
theorem n3197_pure : n3197.noAsk=true := by simp only [n3197,Prim.noAsk,n379_pure,n3196_pure] <;> rfl
def n3198 : Prim := .comp n1 n3197
theorem n3198_pure : n3198.noAsk=true := by simp only [n3198,Prim.noAsk,n1_pure,n3197_pure] <;> rfl
def n3199 : Prim := .pair n3186 n3198
theorem n3199_pure : n3199.noAsk=true := by simp only [n3199,Prim.noAsk,n3186_pure,n3198_pure] <;> rfl
def n3200 : Prim := .pair n110 n3199
theorem n3200_pure : n3200.noAsk=true := by simp only [n3200,Prim.noAsk,n110_pure,n3199_pure] <;> rfl
def n3201 : Prim := .comp n1 n3200
theorem n3201_pure : n3201.noAsk=true := by simp only [n3201,Prim.noAsk,n1_pure,n3200_pure] <;> rfl
def n3202 : Prim := .pair n3000 n3201
theorem n3202_pure : n3202.noAsk=true := by simp only [n3202,Prim.noAsk,n3000_pure,n3201_pure] <;> rfl
def n3203 : Prim := .pair n110 n3202
theorem n3203_pure : n3203.noAsk=true := by simp only [n3203,Prim.noAsk,n110_pure,n3202_pure] <;> rfl
def n3204 : Prim := .comp n1 n3203
theorem n3204_pure : n3204.noAsk=true := by simp only [n3204,Prim.noAsk,n1_pure,n3203_pure] <;> rfl
def n3205 : Prim := .pair n1038 n3204
theorem n3205_pure : n3205.noAsk=true := by simp only [n3205,Prim.noAsk,n1038_pure,n3204_pure] <;> rfl
def n3206 : Prim := .pair n110 n3205
theorem n3206_pure : n3206.noAsk=true := by simp only [n3206,Prim.noAsk,n110_pure,n3205_pure] <;> rfl
def n3207 : Prim := .comp n1 n3206
theorem n3207_pure : n3207.noAsk=true := by simp only [n3207,Prim.noAsk,n1_pure,n3206_pure] <;> rfl
def n3208 : Prim := .pair n3207 n1045
theorem n3208_pure : n3208.noAsk=true := by simp only [n3208,Prim.noAsk,n3207_pure,n1045_pure] <;> rfl
def n3209 : Prim := .pair n379 n3208
theorem n3209_pure : n3209.noAsk=true := by simp only [n3209,Prim.noAsk,n379_pure,n3208_pure] <;> rfl
def n3210 : Prim := .comp n1 n3209
theorem n3210_pure : n3210.noAsk=true := by simp only [n3210,Prim.noAsk,n1_pure,n3209_pure] <;> rfl
def n3211 : Prim := .pair n1038 n3210
theorem n3211_pure : n3211.noAsk=true := by simp only [n3211,Prim.noAsk,n1038_pure,n3210_pure] <;> rfl
def n3212 : Prim := .pair n114 n3211
theorem n3212_pure : n3212.noAsk=true := by simp only [n3212,Prim.noAsk,n114_pure,n3211_pure] <;> rfl
def n3213 : Prim := .comp n1 n3212
theorem n3213_pure : n3213.noAsk=true := by simp only [n3213,Prim.noAsk,n1_pure,n3212_pure] <;> rfl
def n3214 : Prim := .pair n1056 n3171
theorem n3214_pure : n3214.noAsk=true := by simp only [n3214,Prim.noAsk,n1056_pure,n3171_pure] <;> rfl
def n3215 : Prim := .pair n379 n3214
theorem n3215_pure : n3215.noAsk=true := by simp only [n3215,Prim.noAsk,n379_pure,n3214_pure] <;> rfl
def n3216 : Prim := .comp n1 n3215
theorem n3216_pure : n3216.noAsk=true := by simp only [n3216,Prim.noAsk,n1_pure,n3215_pure] <;> rfl
def n3217 : Prim := .pair n1080 n3216
theorem n3217_pure : n3217.noAsk=true := by simp only [n3217,Prim.noAsk,n1080_pure,n3216_pure] <;> rfl
def n3218 : Prim := .pair n379 n3217
theorem n3218_pure : n3218.noAsk=true := by simp only [n3218,Prim.noAsk,n379_pure,n3217_pure] <;> rfl
def n3219 : Prim := .comp n1 n3218
theorem n3219_pure : n3219.noAsk=true := by simp only [n3219,Prim.noAsk,n1_pure,n3218_pure] <;> rfl
def n3220 : Prim := .pair n1050 n3219
theorem n3220_pure : n3220.noAsk=true := by simp only [n3220,Prim.noAsk,n1050_pure,n3219_pure] <;> rfl
def n3221 : Prim := .pair n110 n3220
theorem n3221_pure : n3221.noAsk=true := by simp only [n3221,Prim.noAsk,n110_pure,n3220_pure] <;> rfl
def n3222 : Prim := .comp n1 n3221
theorem n3222_pure : n3222.noAsk=true := by simp only [n3222,Prim.noAsk,n1_pure,n3221_pure] <;> rfl
def n3223 : Prim := .pair n3213 n3222
theorem n3223_pure : n3223.noAsk=true := by simp only [n3223,Prim.noAsk,n3213_pure,n3222_pure] <;> rfl
def n3224 : Prim := .pair n379 n3223
theorem n3224_pure : n3224.noAsk=true := by simp only [n3224,Prim.noAsk,n379_pure,n3223_pure] <;> rfl
def n3225 : Prim := .comp n1 n3224
theorem n3225_pure : n3225.noAsk=true := by simp only [n3225,Prim.noAsk,n1_pure,n3224_pure] <;> rfl
def n3226 : Prim := .pair n3180 n3225
theorem n3226_pure : n3226.noAsk=true := by simp only [n3226,Prim.noAsk,n3180_pure,n3225_pure] <;> rfl
def n3227 : Prim := .pair n110 n3226
theorem n3227_pure : n3227.noAsk=true := by simp only [n3227,Prim.noAsk,n110_pure,n3226_pure] <;> rfl
def n3228 : Prim := .comp n1 n3227
theorem n3228_pure : n3228.noAsk=true := by simp only [n3228,Prim.noAsk,n1_pure,n3227_pure] <;> rfl
def n3229 : Prim := .pair n1065 n3228
theorem n3229_pure : n3229.noAsk=true := by simp only [n3229,Prim.noAsk,n1065_pure,n3228_pure] <;> rfl
def n3230 : Prim := .pair n379 n3229
theorem n3230_pure : n3230.noAsk=true := by simp only [n3230,Prim.noAsk,n379_pure,n3229_pure] <;> rfl
def n3231 : Prim := .comp n1 n3230
theorem n3231_pure : n3231.noAsk=true := by simp only [n3231,Prim.noAsk,n1_pure,n3230_pure] <;> rfl
def n3232 : Prim := .pair n3231 n1045
theorem n3232_pure : n3232.noAsk=true := by simp only [n3232,Prim.noAsk,n3231_pure,n1045_pure] <;> rfl
def n3233 : Prim := .pair n379 n3232
theorem n3233_pure : n3233.noAsk=true := by simp only [n3233,Prim.noAsk,n379_pure,n3232_pure] <;> rfl
def n3234 : Prim := .comp n1 n3233
theorem n3234_pure : n3234.noAsk=true := by simp only [n3234,Prim.noAsk,n1_pure,n3233_pure] <;> rfl
def n3235 : Prim := .pair n1038 n3234
theorem n3235_pure : n3235.noAsk=true := by simp only [n3235,Prim.noAsk,n1038_pure,n3234_pure] <;> rfl
def n3236 : Prim := .pair n114 n3235
theorem n3236_pure : n3236.noAsk=true := by simp only [n3236,Prim.noAsk,n114_pure,n3235_pure] <;> rfl
def n3237 : Prim := .comp n1 n3236
theorem n3237_pure : n3237.noAsk=true := by simp only [n3237,Prim.noAsk,n1_pure,n3236_pure] <;> rfl
def n3238 : Prim := .pair n2874 n1640
theorem n3238_pure : n3238.noAsk=true := by simp only [n3238,Prim.noAsk,n2874_pure,n1640_pure] <;> rfl
def n3239 : Prim := .pair n110 n3238
theorem n3239_pure : n3239.noAsk=true := by simp only [n3239,Prim.noAsk,n110_pure,n3238_pure] <;> rfl
def n3240 : Prim := .comp n1 n3239
theorem n3240_pure : n3240.noAsk=true := by simp only [n3240,Prim.noAsk,n1_pure,n3239_pure] <;> rfl
def n3241 : Prim := .pair n1368 n3240
theorem n3241_pure : n3241.noAsk=true := by simp only [n3241,Prim.noAsk,n1368_pure,n3240_pure] <;> rfl
def n3242 : Prim := .pair n379 n3241
theorem n3242_pure : n3242.noAsk=true := by simp only [n3242,Prim.noAsk,n379_pure,n3241_pure] <;> rfl
def n3243 : Prim := .comp n1 n3242
theorem n3243_pure : n3243.noAsk=true := by simp only [n3243,Prim.noAsk,n1_pure,n3242_pure] <;> rfl
def n3244 : Prim := .pair n1640 n2874
theorem n3244_pure : n3244.noAsk=true := by simp only [n3244,Prim.noAsk,n1640_pure,n2874_pure] <;> rfl
def n3245 : Prim := .pair n110 n3244
theorem n3245_pure : n3245.noAsk=true := by simp only [n3245,Prim.noAsk,n110_pure,n3244_pure] <;> rfl
def n3246 : Prim := .comp n1 n3245
theorem n3246_pure : n3246.noAsk=true := by simp only [n3246,Prim.noAsk,n1_pure,n3245_pure] <;> rfl
def n3247 : Prim := .pair n1368 n3246
theorem n3247_pure : n3247.noAsk=true := by simp only [n3247,Prim.noAsk,n1368_pure,n3246_pure] <;> rfl
def n3248 : Prim := .pair n379 n3247
theorem n3248_pure : n3248.noAsk=true := by simp only [n3248,Prim.noAsk,n379_pure,n3247_pure] <;> rfl
def n3249 : Prim := .comp n1 n3248
theorem n3249_pure : n3249.noAsk=true := by simp only [n3249,Prim.noAsk,n1_pure,n3248_pure] <;> rfl
def n3250 : Prim := .pair n3243 n3249
theorem n3250_pure : n3250.noAsk=true := by simp only [n3250,Prim.noAsk,n3243_pure,n3249_pure] <;> rfl
def n3251 : Prim := .pair n110 n3250
theorem n3251_pure : n3251.noAsk=true := by simp only [n3251,Prim.noAsk,n110_pure,n3250_pure] <;> rfl
def n3252 : Prim := .comp n1 n3251
theorem n3252_pure : n3252.noAsk=true := by simp only [n3252,Prim.noAsk,n1_pure,n3251_pure] <;> rfl
def n3253 : Prim := .pair n1065 n3252
theorem n3253_pure : n3253.noAsk=true := by simp only [n3253,Prim.noAsk,n1065_pure,n3252_pure] <;> rfl
def n3254 : Prim := .pair n379 n3253
theorem n3254_pure : n3254.noAsk=true := by simp only [n3254,Prim.noAsk,n379_pure,n3253_pure] <;> rfl
def n3255 : Prim := .comp n1 n3254
theorem n3255_pure : n3255.noAsk=true := by simp only [n3255,Prim.noAsk,n1_pure,n3254_pure] <;> rfl
def n3256 : Prim := .pair n1056 n3255
theorem n3256_pure : n3256.noAsk=true := by simp only [n3256,Prim.noAsk,n1056_pure,n3255_pure] <;> rfl
def n3257 : Prim := .pair n379 n3256
theorem n3257_pure : n3257.noAsk=true := by simp only [n3257,Prim.noAsk,n379_pure,n3256_pure] <;> rfl
def n3258 : Prim := .comp n1 n3257
theorem n3258_pure : n3258.noAsk=true := by simp only [n3258,Prim.noAsk,n1_pure,n3257_pure] <;> rfl
def n3259 : Prim := .pair n1080 n3258
theorem n3259_pure : n3259.noAsk=true := by simp only [n3259,Prim.noAsk,n1080_pure,n3258_pure] <;> rfl
def n3260 : Prim := .pair n379 n3259
theorem n3260_pure : n3260.noAsk=true := by simp only [n3260,Prim.noAsk,n379_pure,n3259_pure] <;> rfl
def n3261 : Prim := .comp n1 n3260
theorem n3261_pure : n3261.noAsk=true := by simp only [n3261,Prim.noAsk,n1_pure,n3260_pure] <;> rfl
def n3262 : Prim := .pair n1050 n3261
theorem n3262_pure : n3262.noAsk=true := by simp only [n3262,Prim.noAsk,n1050_pure,n3261_pure] <;> rfl
def n3263 : Prim := .pair n110 n3262
theorem n3263_pure : n3263.noAsk=true := by simp only [n3263,Prim.noAsk,n110_pure,n3262_pure] <;> rfl
def n3264 : Prim := .comp n1 n3263
theorem n3264_pure : n3264.noAsk=true := by simp only [n3264,Prim.noAsk,n1_pure,n3263_pure] <;> rfl
def n3265 : Prim := .pair n3237 n3264
theorem n3265_pure : n3265.noAsk=true := by simp only [n3265,Prim.noAsk,n3237_pure,n3264_pure] <;> rfl
def n3266 : Prim := .pair n379 n3265
theorem n3266_pure : n3266.noAsk=true := by simp only [n3266,Prim.noAsk,n379_pure,n3265_pure] <;> rfl
def n3267 : Prim := .comp n1 n3266
theorem n3267_pure : n3267.noAsk=true := by simp only [n3267,Prim.noAsk,n1_pure,n3266_pure] <;> rfl
def n3268 : Prim := .pair n1056 n3258
theorem n3268_pure : n3268.noAsk=true := by simp only [n3268,Prim.noAsk,n1056_pure,n3258_pure] <;> rfl
def n3269 : Prim := .pair n379 n3268
theorem n3269_pure : n3269.noAsk=true := by simp only [n3269,Prim.noAsk,n379_pure,n3268_pure] <;> rfl
def n3270 : Prim := .comp n1 n3269
theorem n3270_pure : n3270.noAsk=true := by simp only [n3270,Prim.noAsk,n1_pure,n3269_pure] <;> rfl
def n3271 : Prim := .pair n1080 n3270
theorem n3271_pure : n3271.noAsk=true := by simp only [n3271,Prim.noAsk,n1080_pure,n3270_pure] <;> rfl
def n3272 : Prim := .pair n379 n3271
theorem n3272_pure : n3272.noAsk=true := by simp only [n3272,Prim.noAsk,n379_pure,n3271_pure] <;> rfl
def n3273 : Prim := .comp n1 n3272
theorem n3273_pure : n3273.noAsk=true := by simp only [n3273,Prim.noAsk,n1_pure,n3272_pure] <;> rfl
def n3274 : Prim := .pair n1050 n3273
theorem n3274_pure : n3274.noAsk=true := by simp only [n3274,Prim.noAsk,n1050_pure,n3273_pure] <;> rfl
def n3275 : Prim := .pair n110 n3274
theorem n3275_pure : n3275.noAsk=true := by simp only [n3275,Prim.noAsk,n110_pure,n3274_pure] <;> rfl
def n3276 : Prim := .comp n1 n3275
theorem n3276_pure : n3276.noAsk=true := by simp only [n3276,Prim.noAsk,n1_pure,n3275_pure] <;> rfl
def n3277 : Prim := .pair n1841 n3276
theorem n3277_pure : n3277.noAsk=true := by simp only [n3277,Prim.noAsk,n1841_pure,n3276_pure] <;> rfl
def n3278 : Prim := .pair n379 n3277
theorem n3278_pure : n3278.noAsk=true := by simp only [n3278,Prim.noAsk,n379_pure,n3277_pure] <;> rfl
def n3279 : Prim := .comp n1 n3278
theorem n3279_pure : n3279.noAsk=true := by simp only [n3279,Prim.noAsk,n1_pure,n3278_pure] <;> rfl
def n3280 : Prim := .pair n3267 n3279
theorem n3280_pure : n3280.noAsk=true := by simp only [n3280,Prim.noAsk,n3267_pure,n3279_pure] <;> rfl
def n3281 : Prim := .pair n110 n3280
theorem n3281_pure : n3281.noAsk=true := by simp only [n3281,Prim.noAsk,n110_pure,n3280_pure] <;> rfl
def n3282 : Prim := .comp n1 n3281
theorem n3282_pure : n3282.noAsk=true := by simp only [n3282,Prim.noAsk,n1_pure,n3281_pure] <;> rfl
def n3283 : Prim := .pair n1065 n3282
theorem n3283_pure : n3283.noAsk=true := by simp only [n3283,Prim.noAsk,n1065_pure,n3282_pure] <;> rfl
def n3284 : Prim := .pair n379 n3283
theorem n3284_pure : n3284.noAsk=true := by simp only [n3284,Prim.noAsk,n379_pure,n3283_pure] <;> rfl
def n3285 : Prim := .comp n1 n3284
theorem n3285_pure : n3285.noAsk=true := by simp only [n3285,Prim.noAsk,n1_pure,n3284_pure] <;> rfl
def n3286 : Prim := .pair n3285 n1045
theorem n3286_pure : n3286.noAsk=true := by simp only [n3286,Prim.noAsk,n3285_pure,n1045_pure] <;> rfl
def n3287 : Prim := .pair n379 n3286
theorem n3287_pure : n3287.noAsk=true := by simp only [n3287,Prim.noAsk,n379_pure,n3286_pure] <;> rfl
def n3288 : Prim := .comp n1 n3287
theorem n3288_pure : n3288.noAsk=true := by simp only [n3288,Prim.noAsk,n1_pure,n3287_pure] <;> rfl
def n3289 : Prim := .pair n1038 n3288
theorem n3289_pure : n3289.noAsk=true := by simp only [n3289,Prim.noAsk,n1038_pure,n3288_pure] <;> rfl
def n3290 : Prim := .pair n114 n3289
theorem n3290_pure : n3290.noAsk=true := by simp only [n3290,Prim.noAsk,n114_pure,n3289_pure] <;> rfl
def n3291 : Prim := .comp n1 n3290
theorem n3291_pure : n3291.noAsk=true := by simp only [n3291,Prim.noAsk,n1_pure,n3290_pure] <;> rfl
def n3292 : Prim := .pair n1056 n3126
theorem n3292_pure : n3292.noAsk=true := by simp only [n3292,Prim.noAsk,n1056_pure,n3126_pure] <;> rfl
def n3293 : Prim := .pair n379 n3292
theorem n3293_pure : n3293.noAsk=true := by simp only [n3293,Prim.noAsk,n379_pure,n3292_pure] <;> rfl
def n3294 : Prim := .comp n1 n3293
theorem n3294_pure : n3294.noAsk=true := by simp only [n3294,Prim.noAsk,n1_pure,n3293_pure] <;> rfl
def n3295 : Prim := .pair n1080 n3294
theorem n3295_pure : n3295.noAsk=true := by simp only [n3295,Prim.noAsk,n1080_pure,n3294_pure] <;> rfl
def n3296 : Prim := .pair n379 n3295
theorem n3296_pure : n3296.noAsk=true := by simp only [n3296,Prim.noAsk,n379_pure,n3295_pure] <;> rfl
def n3297 : Prim := .comp n1 n3296
theorem n3297_pure : n3297.noAsk=true := by simp only [n3297,Prim.noAsk,n1_pure,n3296_pure] <;> rfl
def n3298 : Prim := .pair n1050 n3297
theorem n3298_pure : n3298.noAsk=true := by simp only [n3298,Prim.noAsk,n1050_pure,n3297_pure] <;> rfl
def n3299 : Prim := .pair n110 n3298
theorem n3299_pure : n3299.noAsk=true := by simp only [n3299,Prim.noAsk,n110_pure,n3298_pure] <;> rfl
def n3300 : Prim := .comp n1 n3299
theorem n3300_pure : n3300.noAsk=true := by simp only [n3300,Prim.noAsk,n1_pure,n3299_pure] <;> rfl
def n3301 : Prim := .pair n3291 n3300
theorem n3301_pure : n3301.noAsk=true := by simp only [n3301,Prim.noAsk,n3291_pure,n3300_pure] <;> rfl
def n3302 : Prim := .pair n379 n3301
theorem n3302_pure : n3302.noAsk=true := by simp only [n3302,Prim.noAsk,n379_pure,n3301_pure] <;> rfl
def n3303 : Prim := .comp n1 n3302
theorem n3303_pure : n3303.noAsk=true := by simp only [n3303,Prim.noAsk,n1_pure,n3302_pure] <;> rfl
def n3304 : Prim := .pair n3135 n3303
theorem n3304_pure : n3304.noAsk=true := by simp only [n3304,Prim.noAsk,n3135_pure,n3303_pure] <;> rfl
def n3305 : Prim := .pair n110 n3304
theorem n3305_pure : n3305.noAsk=true := by simp only [n3305,Prim.noAsk,n110_pure,n3304_pure] <;> rfl
def n3306 : Prim := .comp n1 n3305
theorem n3306_pure : n3306.noAsk=true := by simp only [n3306,Prim.noAsk,n1_pure,n3305_pure] <;> rfl
def n3307 : Prim := .pair n1065 n3306
theorem n3307_pure : n3307.noAsk=true := by simp only [n3307,Prim.noAsk,n1065_pure,n3306_pure] <;> rfl
def n3308 : Prim := .pair n379 n3307
theorem n3308_pure : n3308.noAsk=true := by simp only [n3308,Prim.noAsk,n379_pure,n3307_pure] <;> rfl
def n3309 : Prim := .comp n1 n3308
theorem n3309_pure : n3309.noAsk=true := by simp only [n3309,Prim.noAsk,n1_pure,n3308_pure] <;> rfl
def n3310 : Prim := .pair n3309 n1045
theorem n3310_pure : n3310.noAsk=true := by simp only [n3310,Prim.noAsk,n3309_pure,n1045_pure] <;> rfl
def n3311 : Prim := .pair n379 n3310
theorem n3311_pure : n3311.noAsk=true := by simp only [n3311,Prim.noAsk,n379_pure,n3310_pure] <;> rfl
def n3312 : Prim := .comp n1 n3311
theorem n3312_pure : n3312.noAsk=true := by simp only [n3312,Prim.noAsk,n1_pure,n3311_pure] <;> rfl
def n3313 : Prim := .pair n1038 n3312
theorem n3313_pure : n3313.noAsk=true := by simp only [n3313,Prim.noAsk,n1038_pure,n3312_pure] <;> rfl
def n3314 : Prim := .pair n114 n3313
theorem n3314_pure : n3314.noAsk=true := by simp only [n3314,Prim.noAsk,n114_pure,n3313_pure] <;> rfl
def n3315 : Prim := .comp n1 n3314
theorem n3315_pure : n3315.noAsk=true := by simp only [n3315,Prim.noAsk,n1_pure,n3314_pure] <;> rfl
def n3316 : Prim := .pair n1056 n2988
theorem n3316_pure : n3316.noAsk=true := by simp only [n3316,Prim.noAsk,n1056_pure,n2988_pure] <;> rfl
def n3317 : Prim := .pair n379 n3316
theorem n3317_pure : n3317.noAsk=true := by simp only [n3317,Prim.noAsk,n379_pure,n3316_pure] <;> rfl
def n3318 : Prim := .comp n1 n3317
theorem n3318_pure : n3318.noAsk=true := by simp only [n3318,Prim.noAsk,n1_pure,n3317_pure] <;> rfl
def n3319 : Prim := .pair n1080 n3318
theorem n3319_pure : n3319.noAsk=true := by simp only [n3319,Prim.noAsk,n1080_pure,n3318_pure] <;> rfl
def n3320 : Prim := .pair n379 n3319
theorem n3320_pure : n3320.noAsk=true := by simp only [n3320,Prim.noAsk,n379_pure,n3319_pure] <;> rfl
def n3321 : Prim := .comp n1 n3320
theorem n3321_pure : n3321.noAsk=true := by simp only [n3321,Prim.noAsk,n1_pure,n3320_pure] <;> rfl
def n3322 : Prim := .pair n1050 n3321
theorem n3322_pure : n3322.noAsk=true := by simp only [n3322,Prim.noAsk,n1050_pure,n3321_pure] <;> rfl
def n3323 : Prim := .pair n110 n3322
theorem n3323_pure : n3323.noAsk=true := by simp only [n3323,Prim.noAsk,n110_pure,n3322_pure] <;> rfl
def n3324 : Prim := .comp n1 n3323
theorem n3324_pure : n3324.noAsk=true := by simp only [n3324,Prim.noAsk,n1_pure,n3323_pure] <;> rfl
def n3325 : Prim := .pair n3315 n3324
theorem n3325_pure : n3325.noAsk=true := by simp only [n3325,Prim.noAsk,n3315_pure,n3324_pure] <;> rfl
def n3326 : Prim := .pair n379 n3325
theorem n3326_pure : n3326.noAsk=true := by simp only [n3326,Prim.noAsk,n379_pure,n3325_pure] <;> rfl
def n3327 : Prim := .comp n1 n3326
theorem n3327_pure : n3327.noAsk=true := by simp only [n3327,Prim.noAsk,n1_pure,n3326_pure] <;> rfl
def n3328 : Prim := .pair n2997 n3327
theorem n3328_pure : n3328.noAsk=true := by simp only [n3328,Prim.noAsk,n2997_pure,n3327_pure] <;> rfl
def n3329 : Prim := .pair n110 n3328
theorem n3329_pure : n3329.noAsk=true := by simp only [n3329,Prim.noAsk,n110_pure,n3328_pure] <;> rfl
def n3330 : Prim := .comp n1 n3329
theorem n3330_pure : n3330.noAsk=true := by simp only [n3330,Prim.noAsk,n1_pure,n3329_pure] <;> rfl
def n3331 : Prim := .pair n1065 n3330
theorem n3331_pure : n3331.noAsk=true := by simp only [n3331,Prim.noAsk,n1065_pure,n3330_pure] <;> rfl
def n3332 : Prim := .pair n379 n3331
theorem n3332_pure : n3332.noAsk=true := by simp only [n3332,Prim.noAsk,n379_pure,n3331_pure] <;> rfl
def n3333 : Prim := .comp n1 n3332
theorem n3333_pure : n3333.noAsk=true := by simp only [n3333,Prim.noAsk,n1_pure,n3332_pure] <;> rfl
def n3334 : Prim := .pair n3333 n1045
theorem n3334_pure : n3334.noAsk=true := by simp only [n3334,Prim.noAsk,n3333_pure,n1045_pure] <;> rfl
def n3335 : Prim := .pair n379 n3334
theorem n3335_pure : n3335.noAsk=true := by simp only [n3335,Prim.noAsk,n379_pure,n3334_pure] <;> rfl
def n3336 : Prim := .comp n1 n3335
theorem n3336_pure : n3336.noAsk=true := by simp only [n3336,Prim.noAsk,n1_pure,n3335_pure] <;> rfl
def n3337 : Prim := .pair n1038 n3336
theorem n3337_pure : n3337.noAsk=true := by simp only [n3337,Prim.noAsk,n1038_pure,n3336_pure] <;> rfl
def n3338 : Prim := .pair n114 n3337
theorem n3338_pure : n3338.noAsk=true := by simp only [n3338,Prim.noAsk,n114_pure,n3337_pure] <;> rfl
def n3339 : Prim := .comp n1 n3338
theorem n3339_pure : n3339.noAsk=true := by simp only [n3339,Prim.noAsk,n1_pure,n3338_pure] <;> rfl
def n3340 : Prim := .pair n1056 n2943
theorem n3340_pure : n3340.noAsk=true := by simp only [n3340,Prim.noAsk,n1056_pure,n2943_pure] <;> rfl
def n3341 : Prim := .pair n379 n3340
theorem n3341_pure : n3341.noAsk=true := by simp only [n3341,Prim.noAsk,n379_pure,n3340_pure] <;> rfl
def n3342 : Prim := .comp n1 n3341
theorem n3342_pure : n3342.noAsk=true := by simp only [n3342,Prim.noAsk,n1_pure,n3341_pure] <;> rfl
def n3343 : Prim := .pair n1080 n3342
theorem n3343_pure : n3343.noAsk=true := by simp only [n3343,Prim.noAsk,n1080_pure,n3342_pure] <;> rfl
def n3344 : Prim := .pair n379 n3343
theorem n3344_pure : n3344.noAsk=true := by simp only [n3344,Prim.noAsk,n379_pure,n3343_pure] <;> rfl
def n3345 : Prim := .comp n1 n3344
theorem n3345_pure : n3345.noAsk=true := by simp only [n3345,Prim.noAsk,n1_pure,n3344_pure] <;> rfl
def n3346 : Prim := .pair n1050 n3345
theorem n3346_pure : n3346.noAsk=true := by simp only [n3346,Prim.noAsk,n1050_pure,n3345_pure] <;> rfl
def n3347 : Prim := .pair n110 n3346
theorem n3347_pure : n3347.noAsk=true := by simp only [n3347,Prim.noAsk,n110_pure,n3346_pure] <;> rfl
def n3348 : Prim := .comp n1 n3347
theorem n3348_pure : n3348.noAsk=true := by simp only [n3348,Prim.noAsk,n1_pure,n3347_pure] <;> rfl
def n3349 : Prim := .pair n3339 n3348
theorem n3349_pure : n3349.noAsk=true := by simp only [n3349,Prim.noAsk,n3339_pure,n3348_pure] <;> rfl
def n3350 : Prim := .pair n379 n3349
theorem n3350_pure : n3350.noAsk=true := by simp only [n3350,Prim.noAsk,n379_pure,n3349_pure] <;> rfl
def n3351 : Prim := .comp n1 n3350
theorem n3351_pure : n3351.noAsk=true := by simp only [n3351,Prim.noAsk,n1_pure,n3350_pure] <;> rfl
def n3352 : Prim := .pair n2952 n3351
theorem n3352_pure : n3352.noAsk=true := by simp only [n3352,Prim.noAsk,n2952_pure,n3351_pure] <;> rfl
def n3353 : Prim := .pair n110 n3352
theorem n3353_pure : n3353.noAsk=true := by simp only [n3353,Prim.noAsk,n110_pure,n3352_pure] <;> rfl
def n3354 : Prim := .comp n1 n3353
theorem n3354_pure : n3354.noAsk=true := by simp only [n3354,Prim.noAsk,n1_pure,n3353_pure] <;> rfl
def n3355 : Prim := .pair n1065 n3354
theorem n3355_pure : n3355.noAsk=true := by simp only [n3355,Prim.noAsk,n1065_pure,n3354_pure] <;> rfl
def n3356 : Prim := .pair n379 n3355
theorem n3356_pure : n3356.noAsk=true := by simp only [n3356,Prim.noAsk,n379_pure,n3355_pure] <;> rfl
def n3357 : Prim := .comp n1 n3356
theorem n3357_pure : n3357.noAsk=true := by simp only [n3357,Prim.noAsk,n1_pure,n3356_pure] <;> rfl
def n3358 : Prim := .pair n3357 n1045
theorem n3358_pure : n3358.noAsk=true := by simp only [n3358,Prim.noAsk,n3357_pure,n1045_pure] <;> rfl
def n3359 : Prim := .pair n379 n3358
theorem n3359_pure : n3359.noAsk=true := by simp only [n3359,Prim.noAsk,n379_pure,n3358_pure] <;> rfl
def n3360 : Prim := .comp n1 n3359
theorem n3360_pure : n3360.noAsk=true := by simp only [n3360,Prim.noAsk,n1_pure,n3359_pure] <;> rfl
def n3361 : Prim := .pair n1038 n3360
theorem n3361_pure : n3361.noAsk=true := by simp only [n3361,Prim.noAsk,n1038_pure,n3360_pure] <;> rfl
def n3362 : Prim := .pair n114 n3361
theorem n3362_pure : n3362.noAsk=true := by simp only [n3362,Prim.noAsk,n114_pure,n3361_pure] <;> rfl
def n3363 : Prim := .comp n1 n3362
theorem n3363_pure : n3363.noAsk=true := by simp only [n3363,Prim.noAsk,n1_pure,n3362_pure] <;> rfl
def n3364 : Prim := .pair n1056 n2895
theorem n3364_pure : n3364.noAsk=true := by simp only [n3364,Prim.noAsk,n1056_pure,n2895_pure] <;> rfl
def n3365 : Prim := .pair n379 n3364
theorem n3365_pure : n3365.noAsk=true := by simp only [n3365,Prim.noAsk,n379_pure,n3364_pure] <;> rfl
def n3366 : Prim := .comp n1 n3365
theorem n3366_pure : n3366.noAsk=true := by simp only [n3366,Prim.noAsk,n1_pure,n3365_pure] <;> rfl
def n3367 : Prim := .pair n1080 n3366
theorem n3367_pure : n3367.noAsk=true := by simp only [n3367,Prim.noAsk,n1080_pure,n3366_pure] <;> rfl
def n3368 : Prim := .pair n379 n3367
theorem n3368_pure : n3368.noAsk=true := by simp only [n3368,Prim.noAsk,n379_pure,n3367_pure] <;> rfl
def n3369 : Prim := .comp n1 n3368
theorem n3369_pure : n3369.noAsk=true := by simp only [n3369,Prim.noAsk,n1_pure,n3368_pure] <;> rfl
def n3370 : Prim := .pair n1050 n3369
theorem n3370_pure : n3370.noAsk=true := by simp only [n3370,Prim.noAsk,n1050_pure,n3369_pure] <;> rfl
def n3371 : Prim := .pair n110 n3370
theorem n3371_pure : n3371.noAsk=true := by simp only [n3371,Prim.noAsk,n110_pure,n3370_pure] <;> rfl
def n3372 : Prim := .comp n1 n3371
theorem n3372_pure : n3372.noAsk=true := by simp only [n3372,Prim.noAsk,n1_pure,n3371_pure] <;> rfl
def n3373 : Prim := .pair n3363 n3372
theorem n3373_pure : n3373.noAsk=true := by simp only [n3373,Prim.noAsk,n3363_pure,n3372_pure] <;> rfl
def n3374 : Prim := .pair n379 n3373
theorem n3374_pure : n3374.noAsk=true := by simp only [n3374,Prim.noAsk,n379_pure,n3373_pure] <;> rfl
def n3375 : Prim := .comp n1 n3374
theorem n3375_pure : n3375.noAsk=true := by simp only [n3375,Prim.noAsk,n1_pure,n3374_pure] <;> rfl
def n3376 : Prim := .pair n2904 n3375
theorem n3376_pure : n3376.noAsk=true := by simp only [n3376,Prim.noAsk,n2904_pure,n3375_pure] <;> rfl
def n3377 : Prim := .pair n110 n3376
theorem n3377_pure : n3377.noAsk=true := by simp only [n3377,Prim.noAsk,n110_pure,n3376_pure] <;> rfl
def n3378 : Prim := .comp n1 n3377
theorem n3378_pure : n3378.noAsk=true := by simp only [n3378,Prim.noAsk,n1_pure,n3377_pure] <;> rfl
def n3379 : Prim := .pair n1065 n3378
theorem n3379_pure : n3379.noAsk=true := by simp only [n3379,Prim.noAsk,n1065_pure,n3378_pure] <;> rfl
def n3380 : Prim := .pair n379 n3379
theorem n3380_pure : n3380.noAsk=true := by simp only [n3380,Prim.noAsk,n379_pure,n3379_pure] <;> rfl
def n3381 : Prim := .comp n1 n3380
theorem n3381_pure : n3381.noAsk=true := by simp only [n3381,Prim.noAsk,n1_pure,n3380_pure] <;> rfl
def n3382 : Prim := .pair n3381 n1045
theorem n3382_pure : n3382.noAsk=true := by simp only [n3382,Prim.noAsk,n3381_pure,n1045_pure] <;> rfl
def n3383 : Prim := .pair n379 n3382
theorem n3383_pure : n3383.noAsk=true := by simp only [n3383,Prim.noAsk,n379_pure,n3382_pure] <;> rfl
def n3384 : Prim := .comp n1 n3383
theorem n3384_pure : n3384.noAsk=true := by simp only [n3384,Prim.noAsk,n1_pure,n3383_pure] <;> rfl
def n3385 : Prim := .pair n1038 n3384
theorem n3385_pure : n3385.noAsk=true := by simp only [n3385,Prim.noAsk,n1038_pure,n3384_pure] <;> rfl
def n3386 : Prim := .pair n114 n3385
theorem n3386_pure : n3386.noAsk=true := by simp only [n3386,Prim.noAsk,n114_pure,n3385_pure] <;> rfl
def n3387 : Prim := .comp n1 n3386
theorem n3387_pure : n3387.noAsk=true := by simp only [n3387,Prim.noAsk,n1_pure,n3386_pure] <;> rfl
def n3388 : Prim := .pair n1056 n2823
theorem n3388_pure : n3388.noAsk=true := by simp only [n3388,Prim.noAsk,n1056_pure,n2823_pure] <;> rfl
def n3389 : Prim := .pair n379 n3388
theorem n3389_pure : n3389.noAsk=true := by simp only [n3389,Prim.noAsk,n379_pure,n3388_pure] <;> rfl
def n3390 : Prim := .comp n1 n3389
theorem n3390_pure : n3390.noAsk=true := by simp only [n3390,Prim.noAsk,n1_pure,n3389_pure] <;> rfl
def n3391 : Prim := .pair n1080 n3390
theorem n3391_pure : n3391.noAsk=true := by simp only [n3391,Prim.noAsk,n1080_pure,n3390_pure] <;> rfl
def n3392 : Prim := .pair n379 n3391
theorem n3392_pure : n3392.noAsk=true := by simp only [n3392,Prim.noAsk,n379_pure,n3391_pure] <;> rfl
def n3393 : Prim := .comp n1 n3392
theorem n3393_pure : n3393.noAsk=true := by simp only [n3393,Prim.noAsk,n1_pure,n3392_pure] <;> rfl
def n3394 : Prim := .pair n1050 n3393
theorem n3394_pure : n3394.noAsk=true := by simp only [n3394,Prim.noAsk,n1050_pure,n3393_pure] <;> rfl
def n3395 : Prim := .pair n110 n3394
theorem n3395_pure : n3395.noAsk=true := by simp only [n3395,Prim.noAsk,n110_pure,n3394_pure] <;> rfl
def n3396 : Prim := .comp n1 n3395
theorem n3396_pure : n3396.noAsk=true := by simp only [n3396,Prim.noAsk,n1_pure,n3395_pure] <;> rfl
def n3397 : Prim := .pair n3387 n3396
theorem n3397_pure : n3397.noAsk=true := by simp only [n3397,Prim.noAsk,n3387_pure,n3396_pure] <;> rfl
def n3398 : Prim := .pair n379 n3397
theorem n3398_pure : n3398.noAsk=true := by simp only [n3398,Prim.noAsk,n379_pure,n3397_pure] <;> rfl
def n3399 : Prim := .comp n1 n3398
theorem n3399_pure : n3399.noAsk=true := by simp only [n3399,Prim.noAsk,n1_pure,n3398_pure] <;> rfl
def n3400 : Prim := .pair n2832 n3399
theorem n3400_pure : n3400.noAsk=true := by simp only [n3400,Prim.noAsk,n2832_pure,n3399_pure] <;> rfl
def n3401 : Prim := .pair n110 n3400
theorem n3401_pure : n3401.noAsk=true := by simp only [n3401,Prim.noAsk,n110_pure,n3400_pure] <;> rfl
def n3402 : Prim := .comp n1 n3401
theorem n3402_pure : n3402.noAsk=true := by simp only [n3402,Prim.noAsk,n1_pure,n3401_pure] <;> rfl
def n3403 : Prim := .pair n1065 n3402
theorem n3403_pure : n3403.noAsk=true := by simp only [n3403,Prim.noAsk,n1065_pure,n3402_pure] <;> rfl
def n3404 : Prim := .pair n379 n3403
theorem n3404_pure : n3404.noAsk=true := by simp only [n3404,Prim.noAsk,n379_pure,n3403_pure] <;> rfl
def n3405 : Prim := .comp n1 n3404
theorem n3405_pure : n3405.noAsk=true := by simp only [n3405,Prim.noAsk,n1_pure,n3404_pure] <;> rfl
def n3406 : Prim := .pair n3405 n1045
theorem n3406_pure : n3406.noAsk=true := by simp only [n3406,Prim.noAsk,n3405_pure,n1045_pure] <;> rfl
def n3407 : Prim := .pair n379 n3406
theorem n3407_pure : n3407.noAsk=true := by simp only [n3407,Prim.noAsk,n379_pure,n3406_pure] <;> rfl
def n3408 : Prim := .comp n1 n3407
theorem n3408_pure : n3408.noAsk=true := by simp only [n3408,Prim.noAsk,n1_pure,n3407_pure] <;> rfl
def n3409 : Prim := .pair n1038 n3408
theorem n3409_pure : n3409.noAsk=true := by simp only [n3409,Prim.noAsk,n1038_pure,n3408_pure] <;> rfl
def n3410 : Prim := .pair n114 n3409
theorem n3410_pure : n3410.noAsk=true := by simp only [n3410,Prim.noAsk,n114_pure,n3409_pure] <;> rfl
def n3411 : Prim := .comp n1 n3410
theorem n3411_pure : n3411.noAsk=true := by simp only [n3411,Prim.noAsk,n1_pure,n3410_pure] <;> rfl
def n3412 : Prim := .pair n1098 n1041
theorem n3412_pure : n3412.noAsk=true := by simp only [n3412,Prim.noAsk,n1098_pure,n1041_pure] <;> rfl
def n3413 : Prim := .pair n110 n3412
theorem n3413_pure : n3413.noAsk=true := by simp only [n3413,Prim.noAsk,n110_pure,n3412_pure] <;> rfl
def n3414 : Prim := .comp n1 n3413
theorem n3414_pure : n3414.noAsk=true := by simp only [n3414,Prim.noAsk,n1_pure,n3413_pure] <;> rfl
def n3415 : Prim := .pair n1368 n3414
theorem n3415_pure : n3415.noAsk=true := by simp only [n3415,Prim.noAsk,n1368_pure,n3414_pure] <;> rfl
def n3416 : Prim := .pair n379 n3415
theorem n3416_pure : n3416.noAsk=true := by simp only [n3416,Prim.noAsk,n379_pure,n3415_pure] <;> rfl
def n3417 : Prim := .comp n1 n3416
theorem n3417_pure : n3417.noAsk=true := by simp only [n3417,Prim.noAsk,n1_pure,n3416_pure] <;> rfl
def n3418 : Prim := .pair n1041 n1098
theorem n3418_pure : n3418.noAsk=true := by simp only [n3418,Prim.noAsk,n1041_pure,n1098_pure] <;> rfl
def n3419 : Prim := .pair n110 n3418
theorem n3419_pure : n3419.noAsk=true := by simp only [n3419,Prim.noAsk,n110_pure,n3418_pure] <;> rfl
def n3420 : Prim := .comp n1 n3419
theorem n3420_pure : n3420.noAsk=true := by simp only [n3420,Prim.noAsk,n1_pure,n3419_pure] <;> rfl
def n3421 : Prim := .pair n1368 n3420
theorem n3421_pure : n3421.noAsk=true := by simp only [n3421,Prim.noAsk,n1368_pure,n3420_pure] <;> rfl
def n3422 : Prim := .pair n379 n3421
theorem n3422_pure : n3422.noAsk=true := by simp only [n3422,Prim.noAsk,n379_pure,n3421_pure] <;> rfl
def n3423 : Prim := .comp n1 n3422
theorem n3423_pure : n3423.noAsk=true := by simp only [n3423,Prim.noAsk,n1_pure,n3422_pure] <;> rfl
def n3424 : Prim := .pair n3417 n3423
theorem n3424_pure : n3424.noAsk=true := by simp only [n3424,Prim.noAsk,n3417_pure,n3423_pure] <;> rfl
def n3425 : Prim := .pair n110 n3424
theorem n3425_pure : n3425.noAsk=true := by simp only [n3425,Prim.noAsk,n110_pure,n3424_pure] <;> rfl
def n3426 : Prim := .comp n1 n3425
theorem n3426_pure : n3426.noAsk=true := by simp only [n3426,Prim.noAsk,n1_pure,n3425_pure] <;> rfl
def n3427 : Prim := .pair n1065 n3426
theorem n3427_pure : n3427.noAsk=true := by simp only [n3427,Prim.noAsk,n1065_pure,n3426_pure] <;> rfl
def n3428 : Prim := .pair n379 n3427
theorem n3428_pure : n3428.noAsk=true := by simp only [n3428,Prim.noAsk,n379_pure,n3427_pure] <;> rfl
def n3429 : Prim := .comp n1 n3428
theorem n3429_pure : n3429.noAsk=true := by simp only [n3429,Prim.noAsk,n1_pure,n3428_pure] <;> rfl
def n3430 : Prim := .pair n1056 n3429
theorem n3430_pure : n3430.noAsk=true := by simp only [n3430,Prim.noAsk,n1056_pure,n3429_pure] <;> rfl
def n3431 : Prim := .pair n379 n3430
theorem n3431_pure : n3431.noAsk=true := by simp only [n3431,Prim.noAsk,n379_pure,n3430_pure] <;> rfl
def n3432 : Prim := .comp n1 n3431
theorem n3432_pure : n3432.noAsk=true := by simp only [n3432,Prim.noAsk,n1_pure,n3431_pure] <;> rfl
def n3433 : Prim := .pair n1080 n3432
theorem n3433_pure : n3433.noAsk=true := by simp only [n3433,Prim.noAsk,n1080_pure,n3432_pure] <;> rfl
def n3434 : Prim := .pair n379 n3433
theorem n3434_pure : n3434.noAsk=true := by simp only [n3434,Prim.noAsk,n379_pure,n3433_pure] <;> rfl
def n3435 : Prim := .comp n1 n3434
theorem n3435_pure : n3435.noAsk=true := by simp only [n3435,Prim.noAsk,n1_pure,n3434_pure] <;> rfl
def n3436 : Prim := .pair n1050 n3435
theorem n3436_pure : n3436.noAsk=true := by simp only [n3436,Prim.noAsk,n1050_pure,n3435_pure] <;> rfl
def n3437 : Prim := .pair n110 n3436
theorem n3437_pure : n3437.noAsk=true := by simp only [n3437,Prim.noAsk,n110_pure,n3436_pure] <;> rfl
def n3438 : Prim := .comp n1 n3437
theorem n3438_pure : n3438.noAsk=true := by simp only [n3438,Prim.noAsk,n1_pure,n3437_pure] <;> rfl
def n3439 : Prim := .pair n3411 n3438
theorem n3439_pure : n3439.noAsk=true := by simp only [n3439,Prim.noAsk,n3411_pure,n3438_pure] <;> rfl
def n3440 : Prim := .pair n379 n3439
theorem n3440_pure : n3440.noAsk=true := by simp only [n3440,Prim.noAsk,n379_pure,n3439_pure] <;> rfl
def n3441 : Prim := .comp n1 n3440
theorem n3441_pure : n3441.noAsk=true := by simp only [n3441,Prim.noAsk,n1_pure,n3440_pure] <;> rfl
def n3442 : Prim := .pair n1056 n3432
theorem n3442_pure : n3442.noAsk=true := by simp only [n3442,Prim.noAsk,n1056_pure,n3432_pure] <;> rfl
def n3443 : Prim := .pair n379 n3442
theorem n3443_pure : n3443.noAsk=true := by simp only [n3443,Prim.noAsk,n379_pure,n3442_pure] <;> rfl
def n3444 : Prim := .comp n1 n3443
theorem n3444_pure : n3444.noAsk=true := by simp only [n3444,Prim.noAsk,n1_pure,n3443_pure] <;> rfl
def n3445 : Prim := .pair n1080 n3444
theorem n3445_pure : n3445.noAsk=true := by simp only [n3445,Prim.noAsk,n1080_pure,n3444_pure] <;> rfl
def n3446 : Prim := .pair n379 n3445
theorem n3446_pure : n3446.noAsk=true := by simp only [n3446,Prim.noAsk,n379_pure,n3445_pure] <;> rfl
def n3447 : Prim := .comp n1 n3446
theorem n3447_pure : n3447.noAsk=true := by simp only [n3447,Prim.noAsk,n1_pure,n3446_pure] <;> rfl
def n3448 : Prim := .pair n1050 n3447
theorem n3448_pure : n3448.noAsk=true := by simp only [n3448,Prim.noAsk,n1050_pure,n3447_pure] <;> rfl
def n3449 : Prim := .pair n110 n3448
theorem n3449_pure : n3449.noAsk=true := by simp only [n3449,Prim.noAsk,n110_pure,n3448_pure] <;> rfl
def n3450 : Prim := .comp n1 n3449
theorem n3450_pure : n3450.noAsk=true := by simp only [n3450,Prim.noAsk,n1_pure,n3449_pure] <;> rfl
def n3451 : Prim := .pair n1760 n3450
theorem n3451_pure : n3451.noAsk=true := by simp only [n3451,Prim.noAsk,n1760_pure,n3450_pure] <;> rfl
def n3452 : Prim := .pair n379 n3451
theorem n3452_pure : n3452.noAsk=true := by simp only [n3452,Prim.noAsk,n379_pure,n3451_pure] <;> rfl
def n3453 : Prim := .comp n1 n3452
theorem n3453_pure : n3453.noAsk=true := by simp only [n3453,Prim.noAsk,n1_pure,n3452_pure] <;> rfl
def n3454 : Prim := .pair n3441 n3453
theorem n3454_pure : n3454.noAsk=true := by simp only [n3454,Prim.noAsk,n3441_pure,n3453_pure] <;> rfl
def n3455 : Prim := .pair n110 n3454
theorem n3455_pure : n3455.noAsk=true := by simp only [n3455,Prim.noAsk,n110_pure,n3454_pure] <;> rfl
def n3456 : Prim := .comp n1 n3455
theorem n3456_pure : n3456.noAsk=true := by simp only [n3456,Prim.noAsk,n1_pure,n3455_pure] <;> rfl
def n3457 : Prim := .pair n1065 n3456
theorem n3457_pure : n3457.noAsk=true := by simp only [n3457,Prim.noAsk,n1065_pure,n3456_pure] <;> rfl
def n3458 : Prim := .pair n379 n3457
theorem n3458_pure : n3458.noAsk=true := by simp only [n3458,Prim.noAsk,n379_pure,n3457_pure] <;> rfl
def n3459 : Prim := .comp n1 n3458
theorem n3459_pure : n3459.noAsk=true := by simp only [n3459,Prim.noAsk,n1_pure,n3458_pure] <;> rfl
def n3460 : Prim := .pair n3459 n1045
theorem n3460_pure : n3460.noAsk=true := by simp only [n3460,Prim.noAsk,n3459_pure,n1045_pure] <;> rfl
def n3461 : Prim := .pair n379 n3460
theorem n3461_pure : n3461.noAsk=true := by simp only [n3461,Prim.noAsk,n379_pure,n3460_pure] <;> rfl
def n3462 : Prim := .comp n1 n3461
theorem n3462_pure : n3462.noAsk=true := by simp only [n3462,Prim.noAsk,n1_pure,n3461_pure] <;> rfl
def n3463 : Prim := .pair n1038 n3462
theorem n3463_pure : n3463.noAsk=true := by simp only [n3463,Prim.noAsk,n1038_pure,n3462_pure] <;> rfl
def n3464 : Prim := .pair n114 n3463
theorem n3464_pure : n3464.noAsk=true := by simp only [n3464,Prim.noAsk,n114_pure,n3463_pure] <;> rfl
def n3465 : Prim := .comp n1 n3464
theorem n3465_pure : n3465.noAsk=true := by simp only [n3465,Prim.noAsk,n1_pure,n3464_pure] <;> rfl
def n3466 : Prim := .pair n1056 n2784
theorem n3466_pure : n3466.noAsk=true := by simp only [n3466,Prim.noAsk,n1056_pure,n2784_pure] <;> rfl
def n3467 : Prim := .pair n379 n3466
theorem n3467_pure : n3467.noAsk=true := by simp only [n3467,Prim.noAsk,n379_pure,n3466_pure] <;> rfl
def n3468 : Prim := .comp n1 n3467
theorem n3468_pure : n3468.noAsk=true := by simp only [n3468,Prim.noAsk,n1_pure,n3467_pure] <;> rfl
def n3469 : Prim := .pair n1080 n3468
theorem n3469_pure : n3469.noAsk=true := by simp only [n3469,Prim.noAsk,n1080_pure,n3468_pure] <;> rfl
def n3470 : Prim := .pair n379 n3469
theorem n3470_pure : n3470.noAsk=true := by simp only [n3470,Prim.noAsk,n379_pure,n3469_pure] <;> rfl
def n3471 : Prim := .comp n1 n3470
theorem n3471_pure : n3471.noAsk=true := by simp only [n3471,Prim.noAsk,n1_pure,n3470_pure] <;> rfl
def n3472 : Prim := .pair n1050 n3471
theorem n3472_pure : n3472.noAsk=true := by simp only [n3472,Prim.noAsk,n1050_pure,n3471_pure] <;> rfl
def n3473 : Prim := .pair n110 n3472
theorem n3473_pure : n3473.noAsk=true := by simp only [n3473,Prim.noAsk,n110_pure,n3472_pure] <;> rfl
def n3474 : Prim := .comp n1 n3473
theorem n3474_pure : n3474.noAsk=true := by simp only [n3474,Prim.noAsk,n1_pure,n3473_pure] <;> rfl
def n3475 : Prim := .pair n3465 n3474
theorem n3475_pure : n3475.noAsk=true := by simp only [n3475,Prim.noAsk,n3465_pure,n3474_pure] <;> rfl
def n3476 : Prim := .pair n379 n3475
theorem n3476_pure : n3476.noAsk=true := by simp only [n3476,Prim.noAsk,n379_pure,n3475_pure] <;> rfl
def n3477 : Prim := .comp n1 n3476
theorem n3477_pure : n3477.noAsk=true := by simp only [n3477,Prim.noAsk,n1_pure,n3476_pure] <;> rfl
def n3478 : Prim := .pair n2793 n3477
theorem n3478_pure : n3478.noAsk=true := by simp only [n3478,Prim.noAsk,n2793_pure,n3477_pure] <;> rfl
def n3479 : Prim := .pair n110 n3478
theorem n3479_pure : n3479.noAsk=true := by simp only [n3479,Prim.noAsk,n110_pure,n3478_pure] <;> rfl
def n3480 : Prim := .comp n1 n3479
theorem n3480_pure : n3480.noAsk=true := by simp only [n3480,Prim.noAsk,n1_pure,n3479_pure] <;> rfl
def n3481 : Prim := .pair n1065 n3480
theorem n3481_pure : n3481.noAsk=true := by simp only [n3481,Prim.noAsk,n1065_pure,n3480_pure] <;> rfl
def n3482 : Prim := .pair n379 n3481
theorem n3482_pure : n3482.noAsk=true := by simp only [n3482,Prim.noAsk,n379_pure,n3481_pure] <;> rfl
def n3483 : Prim := .comp n1 n3482
theorem n3483_pure : n3483.noAsk=true := by simp only [n3483,Prim.noAsk,n1_pure,n3482_pure] <;> rfl
def n3484 : Prim := .pair n1095 n1045
theorem n3484_pure : n3484.noAsk=true := by simp only [n3484,Prim.noAsk,n1095_pure,n1045_pure] <;> rfl
def n3485 : Prim := .pair n379 n3484
theorem n3485_pure : n3485.noAsk=true := by simp only [n3485,Prim.noAsk,n379_pure,n3484_pure] <;> rfl
def n3486 : Prim := .comp n1 n3485
theorem n3486_pure : n3486.noAsk=true := by simp only [n3486,Prim.noAsk,n1_pure,n3485_pure] <;> rfl
def n3487 : Prim := .pair n3486 n1047
theorem n3487_pure : n3487.noAsk=true := by simp only [n3487,Prim.noAsk,n3486_pure,n1047_pure] <;> rfl
def n3488 : Prim := .pair n110 n3487
theorem n3488_pure : n3488.noAsk=true := by simp only [n3488,Prim.noAsk,n110_pure,n3487_pure] <;> rfl
def n3489 : Prim := .comp n1 n3488
theorem n3489_pure : n3489.noAsk=true := by simp only [n3489,Prim.noAsk,n1_pure,n3488_pure] <;> rfl
def n3490 : Prim := .pair n3483 n3489
theorem n3490_pure : n3490.noAsk=true := by simp only [n3490,Prim.noAsk,n3483_pure,n3489_pure] <;> rfl
def n3491 : Prim := .pair n379 n3490
theorem n3491_pure : n3491.noAsk=true := by simp only [n3491,Prim.noAsk,n379_pure,n3490_pure] <;> rfl
def n3492 : Prim := .comp n1 n3491
theorem n3492_pure : n3492.noAsk=true := by simp only [n3492,Prim.noAsk,n1_pure,n3491_pure] <;> rfl
def n3493 : Prim := .pair n3492 n1068
theorem n3493_pure : n3493.noAsk=true := by simp only [n3493,Prim.noAsk,n3492_pure,n1068_pure] <;> rfl
def n3494 : Prim := .pair n379 n3493
theorem n3494_pure : n3494.noAsk=true := by simp only [n3494,Prim.noAsk,n379_pure,n3493_pure] <;> rfl
def n3495 : Prim := .comp n1 n3494
theorem n3495_pure : n3495.noAsk=true := by simp only [n3495,Prim.noAsk,n1_pure,n3494_pure] <;> rfl
def n3496 : Prim := .pair n1859 n3495
theorem n3496_pure : n3496.noAsk=true := by simp only [n3496,Prim.noAsk,n1859_pure,n3495_pure] <;> rfl
def n3497 : Prim := .pair n114 n3496
theorem n3497_pure : n3497.noAsk=true := by simp only [n3497,Prim.noAsk,n114_pure,n3496_pure] <;> rfl
def n3498 : Prim := .comp n1 n3497
theorem n3498_pure : n3498.noAsk=true := by simp only [n3498,Prim.noAsk,n1_pure,n3497_pure] <;> rfl
def n3499 : Prim := .pair n1050 n1862
theorem n3499_pure : n3499.noAsk=true := by simp only [n3499,Prim.noAsk,n1050_pure,n1862_pure] <;> rfl
def n3500 : Prim := .pair n110 n3499
theorem n3500_pure : n3500.noAsk=true := by simp only [n3500,Prim.noAsk,n110_pure,n3499_pure] <;> rfl
def n3501 : Prim := .comp n1 n3500
theorem n3501_pure : n3501.noAsk=true := by simp only [n3501,Prim.noAsk,n1_pure,n3500_pure] <;> rfl
def n3502 : Prim := .pair n3498 n3501
theorem n3502_pure : n3502.noAsk=true := by simp only [n3502,Prim.noAsk,n3498_pure,n3501_pure] <;> rfl
def n3503 : Prim := .pair n379 n3502
theorem n3503_pure : n3503.noAsk=true := by simp only [n3503,Prim.noAsk,n379_pure,n3502_pure] <;> rfl
def n3504 : Prim := .comp n1 n3503
theorem n3504_pure : n3504.noAsk=true := by simp only [n3504,Prim.noAsk,n1_pure,n3503_pure] <;> rfl
def n3505 : Prim := .pair n1424 n3504
theorem n3505_pure : n3505.noAsk=true := by simp only [n3505,Prim.noAsk,n1424_pure,n3504_pure] <;> rfl
def n3506 : Prim := .pair n379 n3505
theorem n3506_pure : n3506.noAsk=true := by simp only [n3506,Prim.noAsk,n379_pure,n3505_pure] <;> rfl
def n3507 : Prim := .comp n1 n3506
theorem n3507_pure : n3507.noAsk=true := by simp only [n3507,Prim.noAsk,n1_pure,n3506_pure] <;> rfl
def n3508 : Prim := .pair n1045 n1154
theorem n3508_pure : n3508.noAsk=true := by simp only [n3508,Prim.noAsk,n1045_pure,n1154_pure] <;> rfl
def n3509 : Prim := .pair n379 n3508
theorem n3509_pure : n3509.noAsk=true := by simp only [n3509,Prim.noAsk,n379_pure,n3508_pure] <;> rfl
def n3510 : Prim := .comp n1 n3509
theorem n3510_pure : n3510.noAsk=true := by simp only [n3510,Prim.noAsk,n1_pure,n3509_pure] <;> rfl
def n3511 : Prim := .pair n1047 n3510
theorem n3511_pure : n3511.noAsk=true := by simp only [n3511,Prim.noAsk,n1047_pure,n3510_pure] <;> rfl
def n3512 : Prim := .pair n379 n3511
theorem n3512_pure : n3512.noAsk=true := by simp only [n3512,Prim.noAsk,n379_pure,n3511_pure] <;> rfl
def n3513 : Prim := .comp n1 n3512
theorem n3513_pure : n3513.noAsk=true := by simp only [n3513,Prim.noAsk,n1_pure,n3512_pure] <;> rfl
def n3514 : Prim := .pair n1045 n1757
theorem n3514_pure : n3514.noAsk=true := by simp only [n3514,Prim.noAsk,n1045_pure,n1757_pure] <;> rfl
def n3515 : Prim := .pair n379 n3514
theorem n3515_pure : n3515.noAsk=true := by simp only [n3515,Prim.noAsk,n379_pure,n3514_pure] <;> rfl
def n3516 : Prim := .comp n1 n3515
theorem n3516_pure : n3516.noAsk=true := by simp only [n3516,Prim.noAsk,n1_pure,n3515_pure] <;> rfl
def n3517 : Prim := .pair n1284 n3516
theorem n3517_pure : n3517.noAsk=true := by simp only [n3517,Prim.noAsk,n1284_pure,n3516_pure] <;> rfl
def n3518 : Prim := .pair n110 n3517
theorem n3518_pure : n3518.noAsk=true := by simp only [n3518,Prim.noAsk,n110_pure,n3517_pure] <;> rfl
def n3519 : Prim := .comp n1 n3518
theorem n3519_pure : n3519.noAsk=true := by simp only [n3519,Prim.noAsk,n1_pure,n3518_pure] <;> rfl
def n3520 : Prim := .pair n3513 n3519
theorem n3520_pure : n3520.noAsk=true := by simp only [n3520,Prim.noAsk,n3513_pure,n3519_pure] <;> rfl
def n3521 : Prim := .pair n110 n3520
theorem n3521_pure : n3521.noAsk=true := by simp only [n3521,Prim.noAsk,n110_pure,n3520_pure] <;> rfl
def n3522 : Prim := .comp n1 n3521
theorem n3522_pure : n3522.noAsk=true := by simp only [n3522,Prim.noAsk,n1_pure,n3521_pure] <;> rfl
def n3523 : Prim := .pair n1038 n3522
theorem n3523_pure : n3523.noAsk=true := by simp only [n3523,Prim.noAsk,n1038_pure,n3522_pure] <;> rfl
def n3524 : Prim := .pair n110 n3523
theorem n3524_pure : n3524.noAsk=true := by simp only [n3524,Prim.noAsk,n110_pure,n3523_pure] <;> rfl
def n3525 : Prim := .comp n1 n3524
theorem n3525_pure : n3525.noAsk=true := by simp only [n3525,Prim.noAsk,n1_pure,n3524_pure] <;> rfl
def n3526 : Prim := .pair n3507 n3525
theorem n3526_pure : n3526.noAsk=true := by simp only [n3526,Prim.noAsk,n3507_pure,n3525_pure] <;> rfl
def n3527 : Prim := .pair n379 n3526
theorem n3527_pure : n3527.noAsk=true := by simp only [n3527,Prim.noAsk,n379_pure,n3526_pure] <;> rfl
def n3528 : Prim := .comp n1 n3527
theorem n3528_pure : n3528.noAsk=true := by simp only [n3528,Prim.noAsk,n1_pure,n3527_pure] <;> rfl
def n3529 : Prim := .pair n1080 n3528
theorem n3529_pure : n3529.noAsk=true := by simp only [n3529,Prim.noAsk,n1080_pure,n3528_pure] <;> rfl
def n3530 : Prim := .pair n379 n3529
theorem n3530_pure : n3530.noAsk=true := by simp only [n3530,Prim.noAsk,n379_pure,n3529_pure] <;> rfl
def n3531 : Prim := .comp n1 n3530
theorem n3531_pure : n3531.noAsk=true := by simp only [n3531,Prim.noAsk,n1_pure,n3530_pure] <;> rfl
def n3532 : Prim := .pair n3531 n1045
theorem n3532_pure : n3532.noAsk=true := by simp only [n3532,Prim.noAsk,n3531_pure,n1045_pure] <;> rfl
def n3533 : Prim := .pair n379 n3532
theorem n3533_pure : n3533.noAsk=true := by simp only [n3533,Prim.noAsk,n379_pure,n3532_pure] <;> rfl
def n3534 : Prim := .comp n1 n3533
theorem n3534_pure : n3534.noAsk=true := by simp only [n3534,Prim.noAsk,n1_pure,n3533_pure] <;> rfl
def n3535 : Prim := .pair n1038 n3534
theorem n3535_pure : n3535.noAsk=true := by simp only [n3535,Prim.noAsk,n1038_pure,n3534_pure] <;> rfl
def n3536 : Prim := .pair n114 n3535
theorem n3536_pure : n3536.noAsk=true := by simp only [n3536,Prim.noAsk,n114_pure,n3535_pure] <;> rfl
def n3537 : Prim := .comp n1 n3536
theorem n3537_pure : n3537.noAsk=true := by simp only [n3537,Prim.noAsk,n1_pure,n3536_pure] <;> rfl
def n3538 : Prim := .pair n1045 n1278
theorem n3538_pure : n3538.noAsk=true := by simp only [n3538,Prim.noAsk,n1045_pure,n1278_pure] <;> rfl
def n3539 : Prim := .pair n379 n3538
theorem n3539_pure : n3539.noAsk=true := by simp only [n3539,Prim.noAsk,n379_pure,n3538_pure] <;> rfl
def n3540 : Prim := .comp n1 n3539
theorem n3540_pure : n3540.noAsk=true := by simp only [n3540,Prim.noAsk,n1_pure,n3539_pure] <;> rfl
def n3541 : Prim := .pair n3540 n1038
theorem n3541_pure : n3541.noAsk=true := by simp only [n3541,Prim.noAsk,n3540_pure,n1038_pure] <;> rfl
def n3542 : Prim := .pair n110 n3541
theorem n3542_pure : n3542.noAsk=true := by simp only [n3542,Prim.noAsk,n110_pure,n3541_pure] <;> rfl
def n3543 : Prim := .comp n1 n3542
theorem n3543_pure : n3543.noAsk=true := by simp only [n3543,Prim.noAsk,n1_pure,n3542_pure] <;> rfl
def n3544 : Prim := .pair n1368 n3543
theorem n3544_pure : n3544.noAsk=true := by simp only [n3544,Prim.noAsk,n1368_pure,n3543_pure] <;> rfl
def n3545 : Prim := .pair n379 n3544
theorem n3545_pure : n3545.noAsk=true := by simp only [n3545,Prim.noAsk,n379_pure,n3544_pure] <;> rfl
def n3546 : Prim := .comp n1 n3545
theorem n3546_pure : n3546.noAsk=true := by simp only [n3546,Prim.noAsk,n1_pure,n3545_pure] <;> rfl
def n3547 : Prim := .pair n1038 n3540
theorem n3547_pure : n3547.noAsk=true := by simp only [n3547,Prim.noAsk,n1038_pure,n3540_pure] <;> rfl
def n3548 : Prim := .pair n110 n3547
theorem n3548_pure : n3548.noAsk=true := by simp only [n3548,Prim.noAsk,n110_pure,n3547_pure] <;> rfl
def n3549 : Prim := .comp n1 n3548
theorem n3549_pure : n3549.noAsk=true := by simp only [n3549,Prim.noAsk,n1_pure,n3548_pure] <;> rfl
def n3550 : Prim := .pair n1368 n3549
theorem n3550_pure : n3550.noAsk=true := by simp only [n3550,Prim.noAsk,n1368_pure,n3549_pure] <;> rfl
def n3551 : Prim := .pair n379 n3550
theorem n3551_pure : n3551.noAsk=true := by simp only [n3551,Prim.noAsk,n379_pure,n3550_pure] <;> rfl
def n3552 : Prim := .comp n1 n3551
theorem n3552_pure : n3552.noAsk=true := by simp only [n3552,Prim.noAsk,n1_pure,n3551_pure] <;> rfl
def n3553 : Prim := .pair n3546 n3552
theorem n3553_pure : n3553.noAsk=true := by simp only [n3553,Prim.noAsk,n3546_pure,n3552_pure] <;> rfl
def n3554 : Prim := .pair n110 n3553
theorem n3554_pure : n3554.noAsk=true := by simp only [n3554,Prim.noAsk,n110_pure,n3553_pure] <;> rfl
def n3555 : Prim := .comp n1 n3554
theorem n3555_pure : n3555.noAsk=true := by simp only [n3555,Prim.noAsk,n1_pure,n3554_pure] <;> rfl
def n3556 : Prim := .pair n1065 n3555
theorem n3556_pure : n3556.noAsk=true := by simp only [n3556,Prim.noAsk,n1065_pure,n3555_pure] <;> rfl
def n3557 : Prim := .pair n379 n3556
theorem n3557_pure : n3557.noAsk=true := by simp only [n3557,Prim.noAsk,n379_pure,n3556_pure] <;> rfl
def n3558 : Prim := .comp n1 n3557
theorem n3558_pure : n3558.noAsk=true := by simp only [n3558,Prim.noAsk,n1_pure,n3557_pure] <;> rfl
def n3559 : Prim := .pair n1056 n3558
theorem n3559_pure : n3559.noAsk=true := by simp only [n3559,Prim.noAsk,n1056_pure,n3558_pure] <;> rfl
def n3560 : Prim := .pair n379 n3559
theorem n3560_pure : n3560.noAsk=true := by simp only [n3560,Prim.noAsk,n379_pure,n3559_pure] <;> rfl
def n3561 : Prim := .comp n1 n3560
theorem n3561_pure : n3561.noAsk=true := by simp only [n3561,Prim.noAsk,n1_pure,n3560_pure] <;> rfl
def n3562 : Prim := .pair n1080 n3561
theorem n3562_pure : n3562.noAsk=true := by simp only [n3562,Prim.noAsk,n1080_pure,n3561_pure] <;> rfl
def n3563 : Prim := .pair n379 n3562
theorem n3563_pure : n3563.noAsk=true := by simp only [n3563,Prim.noAsk,n379_pure,n3562_pure] <;> rfl
def n3564 : Prim := .comp n1 n3563
theorem n3564_pure : n3564.noAsk=true := by simp only [n3564,Prim.noAsk,n1_pure,n3563_pure] <;> rfl
def n3565 : Prim := .pair n1047 n1281
theorem n3565_pure : n3565.noAsk=true := by simp only [n3565,Prim.noAsk,n1047_pure,n1281_pure] <;> rfl
def n3566 : Prim := .pair n379 n3565
theorem n3566_pure : n3566.noAsk=true := by simp only [n3566,Prim.noAsk,n379_pure,n3565_pure] <;> rfl
def n3567 : Prim := .comp n1 n3566
theorem n3567_pure : n3567.noAsk=true := by simp only [n3567,Prim.noAsk,n1_pure,n3566_pure] <;> rfl
def n3568 : Prim := .pair n3567 n1038
theorem n3568_pure : n3568.noAsk=true := by simp only [n3568,Prim.noAsk,n3567_pure,n1038_pure] <;> rfl
def n3569 : Prim := .pair n110 n3568
theorem n3569_pure : n3569.noAsk=true := by simp only [n3569,Prim.noAsk,n110_pure,n3568_pure] <;> rfl
def n3570 : Prim := .comp n1 n3569
theorem n3570_pure : n3570.noAsk=true := by simp only [n3570,Prim.noAsk,n1_pure,n3569_pure] <;> rfl
def n3571 : Prim := .pair n1368 n3570
theorem n3571_pure : n3571.noAsk=true := by simp only [n3571,Prim.noAsk,n1368_pure,n3570_pure] <;> rfl
def n3572 : Prim := .pair n379 n3571
theorem n3572_pure : n3572.noAsk=true := by simp only [n3572,Prim.noAsk,n379_pure,n3571_pure] <;> rfl
def n3573 : Prim := .comp n1 n3572
theorem n3573_pure : n3573.noAsk=true := by simp only [n3573,Prim.noAsk,n1_pure,n3572_pure] <;> rfl
def n3574 : Prim := .pair n1038 n3567
theorem n3574_pure : n3574.noAsk=true := by simp only [n3574,Prim.noAsk,n1038_pure,n3567_pure] <;> rfl
def n3575 : Prim := .pair n110 n3574
theorem n3575_pure : n3575.noAsk=true := by simp only [n3575,Prim.noAsk,n110_pure,n3574_pure] <;> rfl
def n3576 : Prim := .comp n1 n3575
theorem n3576_pure : n3576.noAsk=true := by simp only [n3576,Prim.noAsk,n1_pure,n3575_pure] <;> rfl
def n3577 : Prim := .pair n1368 n3576
theorem n3577_pure : n3577.noAsk=true := by simp only [n3577,Prim.noAsk,n1368_pure,n3576_pure] <;> rfl
def n3578 : Prim := .pair n379 n3577
theorem n3578_pure : n3578.noAsk=true := by simp only [n3578,Prim.noAsk,n379_pure,n3577_pure] <;> rfl
def n3579 : Prim := .comp n1 n3578
theorem n3579_pure : n3579.noAsk=true := by simp only [n3579,Prim.noAsk,n1_pure,n3578_pure] <;> rfl
def n3580 : Prim := .pair n3573 n3579
theorem n3580_pure : n3580.noAsk=true := by simp only [n3580,Prim.noAsk,n3573_pure,n3579_pure] <;> rfl
def n3581 : Prim := .pair n110 n3580
theorem n3581_pure : n3581.noAsk=true := by simp only [n3581,Prim.noAsk,n110_pure,n3580_pure] <;> rfl
def n3582 : Prim := .comp n1 n3581
theorem n3582_pure : n3582.noAsk=true := by simp only [n3582,Prim.noAsk,n1_pure,n3581_pure] <;> rfl
def n3583 : Prim := .pair n1065 n3582
theorem n3583_pure : n3583.noAsk=true := by simp only [n3583,Prim.noAsk,n1065_pure,n3582_pure] <;> rfl
def n3584 : Prim := .pair n379 n3583
theorem n3584_pure : n3584.noAsk=true := by simp only [n3584,Prim.noAsk,n379_pure,n3583_pure] <;> rfl
def n3585 : Prim := .comp n1 n3584
theorem n3585_pure : n3585.noAsk=true := by simp only [n3585,Prim.noAsk,n1_pure,n3584_pure] <;> rfl
def n3586 : Prim := .pair n1056 n3585
theorem n3586_pure : n3586.noAsk=true := by simp only [n3586,Prim.noAsk,n1056_pure,n3585_pure] <;> rfl
def n3587 : Prim := .pair n379 n3586
theorem n3587_pure : n3587.noAsk=true := by simp only [n3587,Prim.noAsk,n379_pure,n3586_pure] <;> rfl
def n3588 : Prim := .comp n1 n3587
theorem n3588_pure : n3588.noAsk=true := by simp only [n3588,Prim.noAsk,n1_pure,n3587_pure] <;> rfl
def n3589 : Prim := .pair n1080 n3588
theorem n3589_pure : n3589.noAsk=true := by simp only [n3589,Prim.noAsk,n1080_pure,n3588_pure] <;> rfl
def n3590 : Prim := .pair n379 n3589
theorem n3590_pure : n3590.noAsk=true := by simp only [n3590,Prim.noAsk,n379_pure,n3589_pure] <;> rfl
def n3591 : Prim := .comp n1 n3590
theorem n3591_pure : n3591.noAsk=true := by simp only [n3591,Prim.noAsk,n1_pure,n3590_pure] <;> rfl
def n3592 : Prim := .pair n3564 n3591
theorem n3592_pure : n3592.noAsk=true := by simp only [n3592,Prim.noAsk,n3564_pure,n3591_pure] <;> rfl
def n3593 : Prim := .pair n110 n3592
theorem n3593_pure : n3593.noAsk=true := by simp only [n3593,Prim.noAsk,n110_pure,n3592_pure] <;> rfl
def n3594 : Prim := .comp n1 n3593
theorem n3594_pure : n3594.noAsk=true := by simp only [n3594,Prim.noAsk,n1_pure,n3593_pure] <;> rfl
def n3595 : Prim := .pair n1074 n3594
theorem n3595_pure : n3595.noAsk=true := by simp only [n3595,Prim.noAsk,n1074_pure,n3594_pure] <;> rfl
def n3596 : Prim := .pair n379 n3595
theorem n3596_pure : n3596.noAsk=true := by simp only [n3596,Prim.noAsk,n379_pure,n3595_pure] <;> rfl
def n3597 : Prim := .comp n1 n3596
theorem n3597_pure : n3597.noAsk=true := by simp only [n3597,Prim.noAsk,n1_pure,n3596_pure] <;> rfl
def n3598 : Prim := .pair n1080 n3597
theorem n3598_pure : n3598.noAsk=true := by simp only [n3598,Prim.noAsk,n1080_pure,n3597_pure] <;> rfl
def n3599 : Prim := .pair n379 n3598
theorem n3599_pure : n3599.noAsk=true := by simp only [n3599,Prim.noAsk,n379_pure,n3598_pure] <;> rfl
def n3600 : Prim := .comp n1 n3599
theorem n3600_pure : n3600.noAsk=true := by simp only [n3600,Prim.noAsk,n1_pure,n3599_pure] <;> rfl
def n3601 : Prim := .pair n1050 n3600
theorem n3601_pure : n3601.noAsk=true := by simp only [n3601,Prim.noAsk,n1050_pure,n3600_pure] <;> rfl
def n3602 : Prim := .pair n110 n3601
theorem n3602_pure : n3602.noAsk=true := by simp only [n3602,Prim.noAsk,n110_pure,n3601_pure] <;> rfl
def n3603 : Prim := .comp n1 n3602
theorem n3603_pure : n3603.noAsk=true := by simp only [n3603,Prim.noAsk,n1_pure,n3602_pure] <;> rfl
def n3604 : Prim := .pair n3537 n3603
theorem n3604_pure : n3604.noAsk=true := by simp only [n3604,Prim.noAsk,n3537_pure,n3603_pure] <;> rfl
def n3605 : Prim := .pair n379 n3604
theorem n3605_pure : n3605.noAsk=true := by simp only [n3605,Prim.noAsk,n379_pure,n3604_pure] <;> rfl
def n3606 : Prim := .comp n1 n3605
theorem n3606_pure : n3606.noAsk=true := by simp only [n3606,Prim.noAsk,n1_pure,n3605_pure] <;> rfl
def n3607 : Prim := .pair n1045 n3510
theorem n3607_pure : n3607.noAsk=true := by simp only [n3607,Prim.noAsk,n1045_pure,n3510_pure] <;> rfl
def n3608 : Prim := .pair n379 n3607
theorem n3608_pure : n3608.noAsk=true := by simp only [n3608,Prim.noAsk,n379_pure,n3607_pure] <;> rfl
def n3609 : Prim := .comp n1 n3608
theorem n3609_pure : n3609.noAsk=true := by simp only [n3609,Prim.noAsk,n1_pure,n3608_pure] <;> rfl
def n3610 : Prim := .pair n3567 n1284
theorem n3610_pure : n3610.noAsk=true := by simp only [n3610,Prim.noAsk,n3567_pure,n1284_pure] <;> rfl
def n3611 : Prim := .pair n110 n3610
theorem n3611_pure : n3611.noAsk=true := by simp only [n3611,Prim.noAsk,n110_pure,n3610_pure] <;> rfl
def n3612 : Prim := .comp n1 n3611
theorem n3612_pure : n3612.noAsk=true := by simp only [n3612,Prim.noAsk,n1_pure,n3611_pure] <;> rfl
def n3613 : Prim := .pair n3612 n3516
theorem n3613_pure : n3613.noAsk=true := by simp only [n3613,Prim.noAsk,n3612_pure,n3516_pure] <;> rfl
def n3614 : Prim := .pair n110 n3613
theorem n3614_pure : n3614.noAsk=true := by simp only [n3614,Prim.noAsk,n110_pure,n3613_pure] <;> rfl
def n3615 : Prim := .comp n1 n3614
theorem n3615_pure : n3615.noAsk=true := by simp only [n3615,Prim.noAsk,n1_pure,n3614_pure] <;> rfl
def n3616 : Prim := .pair n3609 n3615
theorem n3616_pure : n3616.noAsk=true := by simp only [n3616,Prim.noAsk,n3609_pure,n3615_pure] <;> rfl
def n3617 : Prim := .pair n110 n3616
theorem n3617_pure : n3617.noAsk=true := by simp only [n3617,Prim.noAsk,n110_pure,n3616_pure] <;> rfl
def n3618 : Prim := .comp n1 n3617
theorem n3618_pure : n3618.noAsk=true := by simp only [n3618,Prim.noAsk,n1_pure,n3617_pure] <;> rfl
def n3619 : Prim := .pair n1038 n3618
theorem n3619_pure : n3619.noAsk=true := by simp only [n3619,Prim.noAsk,n1038_pure,n3618_pure] <;> rfl
def n3620 : Prim := .pair n110 n3619
theorem n3620_pure : n3620.noAsk=true := by simp only [n3620,Prim.noAsk,n110_pure,n3619_pure] <;> rfl
def n3621 : Prim := .comp n1 n3620
theorem n3621_pure : n3621.noAsk=true := by simp only [n3621,Prim.noAsk,n1_pure,n3620_pure] <;> rfl
def n3622 : Prim := .pair n3507 n3621
theorem n3622_pure : n3622.noAsk=true := by simp only [n3622,Prim.noAsk,n3507_pure,n3621_pure] <;> rfl
def n3623 : Prim := .pair n379 n3622
theorem n3623_pure : n3623.noAsk=true := by simp only [n3623,Prim.noAsk,n379_pure,n3622_pure] <;> rfl
def n3624 : Prim := .comp n1 n3623
theorem n3624_pure : n3624.noAsk=true := by simp only [n3624,Prim.noAsk,n1_pure,n3623_pure] <;> rfl
def n3625 : Prim := .pair n1080 n3624
theorem n3625_pure : n3625.noAsk=true := by simp only [n3625,Prim.noAsk,n1080_pure,n3624_pure] <;> rfl
def n3626 : Prim := .pair n379 n3625
theorem n3626_pure : n3626.noAsk=true := by simp only [n3626,Prim.noAsk,n379_pure,n3625_pure] <;> rfl
def n3627 : Prim := .comp n1 n3626
theorem n3627_pure : n3627.noAsk=true := by simp only [n3627,Prim.noAsk,n1_pure,n3626_pure] <;> rfl
def n3628 : Prim := .pair n3627 n1045
theorem n3628_pure : n3628.noAsk=true := by simp only [n3628,Prim.noAsk,n3627_pure,n1045_pure] <;> rfl
def n3629 : Prim := .pair n379 n3628
theorem n3629_pure : n3629.noAsk=true := by simp only [n3629,Prim.noAsk,n379_pure,n3628_pure] <;> rfl
def n3630 : Prim := .comp n1 n3629
theorem n3630_pure : n3630.noAsk=true := by simp only [n3630,Prim.noAsk,n1_pure,n3629_pure] <;> rfl
def n3631 : Prim := .pair n1038 n3630
theorem n3631_pure : n3631.noAsk=true := by simp only [n3631,Prim.noAsk,n1038_pure,n3630_pure] <;> rfl
def n3632 : Prim := .pair n114 n3631
theorem n3632_pure : n3632.noAsk=true := by simp only [n3632,Prim.noAsk,n114_pure,n3631_pure] <;> rfl
def n3633 : Prim := .comp n1 n3632
theorem n3633_pure : n3633.noAsk=true := by simp only [n3633,Prim.noAsk,n1_pure,n3632_pure] <;> rfl
def n3634 : Prim := .pair n3540 n1041
theorem n3634_pure : n3634.noAsk=true := by simp only [n3634,Prim.noAsk,n3540_pure,n1041_pure] <;> rfl
def n3635 : Prim := .pair n110 n3634
theorem n3635_pure : n3635.noAsk=true := by simp only [n3635,Prim.noAsk,n110_pure,n3634_pure] <;> rfl
def n3636 : Prim := .comp n1 n3635
theorem n3636_pure : n3636.noAsk=true := by simp only [n3636,Prim.noAsk,n1_pure,n3635_pure] <;> rfl
def n3637 : Prim := .pair n1368 n3636
theorem n3637_pure : n3637.noAsk=true := by simp only [n3637,Prim.noAsk,n1368_pure,n3636_pure] <;> rfl
def n3638 : Prim := .pair n379 n3637
theorem n3638_pure : n3638.noAsk=true := by simp only [n3638,Prim.noAsk,n379_pure,n3637_pure] <;> rfl
def n3639 : Prim := .comp n1 n3638
theorem n3639_pure : n3639.noAsk=true := by simp only [n3639,Prim.noAsk,n1_pure,n3638_pure] <;> rfl
def n3640 : Prim := .pair n1041 n3540
theorem n3640_pure : n3640.noAsk=true := by simp only [n3640,Prim.noAsk,n1041_pure,n3540_pure] <;> rfl
def n3641 : Prim := .pair n110 n3640
theorem n3641_pure : n3641.noAsk=true := by simp only [n3641,Prim.noAsk,n110_pure,n3640_pure] <;> rfl
def n3642 : Prim := .comp n1 n3641
theorem n3642_pure : n3642.noAsk=true := by simp only [n3642,Prim.noAsk,n1_pure,n3641_pure] <;> rfl
def n3643 : Prim := .pair n1368 n3642
theorem n3643_pure : n3643.noAsk=true := by simp only [n3643,Prim.noAsk,n1368_pure,n3642_pure] <;> rfl
def n3644 : Prim := .pair n379 n3643
theorem n3644_pure : n3644.noAsk=true := by simp only [n3644,Prim.noAsk,n379_pure,n3643_pure] <;> rfl
def n3645 : Prim := .comp n1 n3644
theorem n3645_pure : n3645.noAsk=true := by simp only [n3645,Prim.noAsk,n1_pure,n3644_pure] <;> rfl
def n3646 : Prim := .pair n3639 n3645
theorem n3646_pure : n3646.noAsk=true := by simp only [n3646,Prim.noAsk,n3639_pure,n3645_pure] <;> rfl
def n3647 : Prim := .pair n110 n3646
theorem n3647_pure : n3647.noAsk=true := by simp only [n3647,Prim.noAsk,n110_pure,n3646_pure] <;> rfl
def n3648 : Prim := .comp n1 n3647
theorem n3648_pure : n3648.noAsk=true := by simp only [n3648,Prim.noAsk,n1_pure,n3647_pure] <;> rfl
def n3649 : Prim := .pair n1065 n3648
theorem n3649_pure : n3649.noAsk=true := by simp only [n3649,Prim.noAsk,n1065_pure,n3648_pure] <;> rfl
def n3650 : Prim := .pair n379 n3649
theorem n3650_pure : n3650.noAsk=true := by simp only [n3650,Prim.noAsk,n379_pure,n3649_pure] <;> rfl
def n3651 : Prim := .comp n1 n3650
theorem n3651_pure : n3651.noAsk=true := by simp only [n3651,Prim.noAsk,n1_pure,n3650_pure] <;> rfl
def n3652 : Prim := .pair n1056 n3651
theorem n3652_pure : n3652.noAsk=true := by simp only [n3652,Prim.noAsk,n1056_pure,n3651_pure] <;> rfl
def n3653 : Prim := .pair n379 n3652
theorem n3653_pure : n3653.noAsk=true := by simp only [n3653,Prim.noAsk,n379_pure,n3652_pure] <;> rfl
def n3654 : Prim := .comp n1 n3653
theorem n3654_pure : n3654.noAsk=true := by simp only [n3654,Prim.noAsk,n1_pure,n3653_pure] <;> rfl
def n3655 : Prim := .pair n1080 n3654
theorem n3655_pure : n3655.noAsk=true := by simp only [n3655,Prim.noAsk,n1080_pure,n3654_pure] <;> rfl
def n3656 : Prim := .pair n379 n3655
theorem n3656_pure : n3656.noAsk=true := by simp only [n3656,Prim.noAsk,n379_pure,n3655_pure] <;> rfl
def n3657 : Prim := .comp n1 n3656
theorem n3657_pure : n3657.noAsk=true := by simp only [n3657,Prim.noAsk,n1_pure,n3656_pure] <;> rfl
def n3658 : Prim := .pair n1047 n1041
theorem n3658_pure : n3658.noAsk=true := by simp only [n3658,Prim.noAsk,n1047_pure,n1041_pure] <;> rfl
def n3659 : Prim := .pair n110 n3658
theorem n3659_pure : n3659.noAsk=true := by simp only [n3659,Prim.noAsk,n110_pure,n3658_pure] <;> rfl
def n3660 : Prim := .comp n1 n3659
theorem n3660_pure : n3660.noAsk=true := by simp only [n3660,Prim.noAsk,n1_pure,n3659_pure] <;> rfl
def n3661 : Prim := .pair n1045 n3660
theorem n3661_pure : n3661.noAsk=true := by simp only [n3661,Prim.noAsk,n1045_pure,n3660_pure] <;> rfl
def n3662 : Prim := .pair n110 n3661
theorem n3662_pure : n3662.noAsk=true := by simp only [n3662,Prim.noAsk,n110_pure,n3661_pure] <;> rfl
def n3663 : Prim := .comp n1 n3662
theorem n3663_pure : n3663.noAsk=true := by simp only [n3663,Prim.noAsk,n1_pure,n3662_pure] <;> rfl
def n3664 : Prim := .pair n1136 n1095
theorem n3664_pure : n3664.noAsk=true := by simp only [n3664,Prim.noAsk,n1136_pure,n1095_pure] <;> rfl
def n3665 : Prim := .pair n379 n3664
theorem n3665_pure : n3665.noAsk=true := by simp only [n3665,Prim.noAsk,n379_pure,n3664_pure] <;> rfl
def n3666 : Prim := .comp n1 n3665
theorem n3666_pure : n3666.noAsk=true := by simp only [n3666,Prim.noAsk,n1_pure,n3665_pure] <;> rfl
def n3667 : Prim := .pair n1136 n1148
theorem n3667_pure : n3667.noAsk=true := by simp only [n3667,Prim.noAsk,n1136_pure,n1148_pure] <;> rfl
def n3668 : Prim := .pair n379 n3667
theorem n3668_pure : n3668.noAsk=true := by simp only [n3668,Prim.noAsk,n379_pure,n3667_pure] <;> rfl
def n3669 : Prim := .comp n1 n3668
theorem n3669_pure : n3669.noAsk=true := by simp only [n3669,Prim.noAsk,n1_pure,n3668_pure] <;> rfl
def n3670 : Prim := .pair n1080 n1086
theorem n3670_pure : n3670.noAsk=true := by simp only [n3670,Prim.noAsk,n1080_pure,n1086_pure] <;> rfl
def n3671 : Prim := .pair n379 n3670
theorem n3671_pure : n3671.noAsk=true := by simp only [n3671,Prim.noAsk,n379_pure,n3670_pure] <;> rfl
def n3672 : Prim := .comp n1 n3671
theorem n3672_pure : n3672.noAsk=true := by simp only [n3672,Prim.noAsk,n1_pure,n3671_pure] <;> rfl
def n3673 : Prim := .pair n1133 n1095
theorem n3673_pure : n3673.noAsk=true := by simp only [n3673,Prim.noAsk,n1133_pure,n1095_pure] <;> rfl
def n3674 : Prim := .pair n379 n3673
theorem n3674_pure : n3674.noAsk=true := by simp only [n3674,Prim.noAsk,n379_pure,n3673_pure] <;> rfl
def n3675 : Prim := .comp n1 n3674
theorem n3675_pure : n3675.noAsk=true := by simp only [n3675,Prim.noAsk,n1_pure,n3674_pure] <;> rfl
def n3676 : Prim := .pair n1056 n3675
theorem n3676_pure : n3676.noAsk=true := by simp only [n3676,Prim.noAsk,n1056_pure,n3675_pure] <;> rfl
def n3677 : Prim := .pair n379 n3676
theorem n3677_pure : n3677.noAsk=true := by simp only [n3677,Prim.noAsk,n379_pure,n3676_pure] <;> rfl
def n3678 : Prim := .comp n1 n3677
theorem n3678_pure : n3678.noAsk=true := by simp only [n3678,Prim.noAsk,n1_pure,n3677_pure] <;> rfl
def n3679 : Prim := .pair n1080 n3678
theorem n3679_pure : n3679.noAsk=true := by simp only [n3679,Prim.noAsk,n1080_pure,n3678_pure] <;> rfl
def n3680 : Prim := .pair n379 n3679
theorem n3680_pure : n3680.noAsk=true := by simp only [n3680,Prim.noAsk,n379_pure,n3679_pure] <;> rfl
def n3681 : Prim := .comp n1 n3680
theorem n3681_pure : n3681.noAsk=true := by simp only [n3681,Prim.noAsk,n1_pure,n3680_pure] <;> rfl
def n3682 : Prim := .pair n1133 n1148
theorem n3682_pure : n3682.noAsk=true := by simp only [n3682,Prim.noAsk,n1133_pure,n1148_pure] <;> rfl
def n3683 : Prim := .pair n379 n3682
theorem n3683_pure : n3683.noAsk=true := by simp only [n3683,Prim.noAsk,n379_pure,n3682_pure] <;> rfl
def n3684 : Prim := .comp n1 n3683
theorem n3684_pure : n3684.noAsk=true := by simp only [n3684,Prim.noAsk,n1_pure,n3683_pure] <;> rfl
def n3685 : Prim := .pair n1080 n3684
theorem n3685_pure : n3685.noAsk=true := by simp only [n3685,Prim.noAsk,n1080_pure,n3684_pure] <;> rfl
def n3686 : Prim := .pair n379 n3685
theorem n3686_pure : n3686.noAsk=true := by simp only [n3686,Prim.noAsk,n379_pure,n3685_pure] <;> rfl
def n3687 : Prim := .comp n1 n3686
theorem n3687_pure : n3687.noAsk=true := by simp only [n3687,Prim.noAsk,n1_pure,n3686_pure] <;> rfl
def n3688 : Prim := .pair n3681 n3687
theorem n3688_pure : n3688.noAsk=true := by simp only [n3688,Prim.noAsk,n3681_pure,n3687_pure] <;> rfl
def n3689 : Prim := .pair n110 n3688
theorem n3689_pure : n3689.noAsk=true := by simp only [n3689,Prim.noAsk,n110_pure,n3688_pure] <;> rfl
def n3690 : Prim := .comp n1 n3689
theorem n3690_pure : n3690.noAsk=true := by simp only [n3690,Prim.noAsk,n1_pure,n3689_pure] <;> rfl
def n3691 : Prim := .pair n1065 n3690
theorem n3691_pure : n3691.noAsk=true := by simp only [n3691,Prim.noAsk,n1065_pure,n3690_pure] <;> rfl
def n3692 : Prim := .pair n379 n3691
theorem n3692_pure : n3692.noAsk=true := by simp only [n3692,Prim.noAsk,n379_pure,n3691_pure] <;> rfl
def n3693 : Prim := .comp n1 n3692
theorem n3693_pure : n3693.noAsk=true := by simp only [n3693,Prim.noAsk,n1_pure,n3692_pure] <;> rfl
def n3694 : Prim := .pair n1080 n3693
theorem n3694_pure : n3694.noAsk=true := by simp only [n3694,Prim.noAsk,n1080_pure,n3693_pure] <;> rfl
def n3695 : Prim := .pair n379 n3694
theorem n3695_pure : n3695.noAsk=true := by simp only [n3695,Prim.noAsk,n379_pure,n3694_pure] <;> rfl
def n3696 : Prim := .comp n1 n3695
theorem n3696_pure : n3696.noAsk=true := by simp only [n3696,Prim.noAsk,n1_pure,n3695_pure] <;> rfl
def n3697 : Prim := .pair n1080 n3696
theorem n3697_pure : n3697.noAsk=true := by simp only [n3697,Prim.noAsk,n1080_pure,n3696_pure] <;> rfl
def n3698 : Prim := .pair n379 n3697
theorem n3698_pure : n3698.noAsk=true := by simp only [n3698,Prim.noAsk,n379_pure,n3697_pure] <;> rfl
def n3699 : Prim := .comp n1 n3698
theorem n3699_pure : n3699.noAsk=true := by simp only [n3699,Prim.noAsk,n1_pure,n3698_pure] <;> rfl
def n3700 : Prim := .pair n3672 n3699
theorem n3700_pure : n3700.noAsk=true := by simp only [n3700,Prim.noAsk,n3672_pure,n3699_pure] <;> rfl
def n3701 : Prim := .pair n110 n3700
theorem n3701_pure : n3701.noAsk=true := by simp only [n3701,Prim.noAsk,n110_pure,n3700_pure] <;> rfl
def n3702 : Prim := .comp n1 n3701
theorem n3702_pure : n3702.noAsk=true := by simp only [n3702,Prim.noAsk,n1_pure,n3701_pure] <;> rfl
def n3703 : Prim := .pair n1074 n3702
theorem n3703_pure : n3703.noAsk=true := by simp only [n3703,Prim.noAsk,n1074_pure,n3702_pure] <;> rfl
def n3704 : Prim := .pair n379 n3703
theorem n3704_pure : n3704.noAsk=true := by simp only [n3704,Prim.noAsk,n379_pure,n3703_pure] <;> rfl
def n3705 : Prim := .comp n1 n3704
theorem n3705_pure : n3705.noAsk=true := by simp only [n3705,Prim.noAsk,n1_pure,n3704_pure] <;> rfl
def n3706 : Prim := .pair n3669 n3705
theorem n3706_pure : n3706.noAsk=true := by simp only [n3706,Prim.noAsk,n3669_pure,n3705_pure] <;> rfl
def n3707 : Prim := .pair n110 n3706
theorem n3707_pure : n3707.noAsk=true := by simp only [n3707,Prim.noAsk,n110_pure,n3706_pure] <;> rfl
def n3708 : Prim := .comp n1 n3707
theorem n3708_pure : n3708.noAsk=true := by simp only [n3708,Prim.noAsk,n1_pure,n3707_pure] <;> rfl
def n3709 : Prim := .pair n3666 n3708
theorem n3709_pure : n3709.noAsk=true := by simp only [n3709,Prim.noAsk,n3666_pure,n3708_pure] <;> rfl
def n3710 : Prim := .pair n110 n3709
theorem n3710_pure : n3710.noAsk=true := by simp only [n3710,Prim.noAsk,n110_pure,n3709_pure] <;> rfl
def n3711 : Prim := .comp n1 n3710
theorem n3711_pure : n3711.noAsk=true := by simp only [n3711,Prim.noAsk,n1_pure,n3710_pure] <;> rfl
def n3712 : Prim := .pair n3711 n1059
theorem n3712_pure : n3712.noAsk=true := by simp only [n3712,Prim.noAsk,n3711_pure,n1059_pure] <;> rfl
def n3713 : Prim := .pair n379 n3712
theorem n3713_pure : n3713.noAsk=true := by simp only [n3713,Prim.noAsk,n379_pure,n3712_pure] <;> rfl
def n3714 : Prim := .comp n1 n3713
theorem n3714_pure : n3714.noAsk=true := by simp only [n3714,Prim.noAsk,n1_pure,n3713_pure] <;> rfl
def n3715 : Prim := .pair n3663 n3714
theorem n3715_pure : n3715.noAsk=true := by simp only [n3715,Prim.noAsk,n3663_pure,n3714_pure] <;> rfl
def n3716 : Prim := .pair n114 n3715
theorem n3716_pure : n3716.noAsk=true := by simp only [n3716,Prim.noAsk,n114_pure,n3715_pure] <;> rfl
def n3717 : Prim := .comp n1 n3716
theorem n3717_pure : n3717.noAsk=true := by simp only [n3717,Prim.noAsk,n1_pure,n3716_pure] <;> rfl
def n3718 : Prim := .pair n1050 n1045
theorem n3718_pure : n3718.noAsk=true := by simp only [n3718,Prim.noAsk,n1050_pure,n1045_pure] <;> rfl
def n3719 : Prim := .pair n110 n3718
theorem n3719_pure : n3719.noAsk=true := by simp only [n3719,Prim.noAsk,n110_pure,n3718_pure] <;> rfl
def n3720 : Prim := .comp n1 n3719
theorem n3720_pure : n3720.noAsk=true := by simp only [n3720,Prim.noAsk,n1_pure,n3719_pure] <;> rfl
def n3721 : Prim := .pair n3717 n3720
theorem n3721_pure : n3721.noAsk=true := by simp only [n3721,Prim.noAsk,n3717_pure,n3720_pure] <;> rfl
def n3722 : Prim := .pair n379 n3721
theorem n3722_pure : n3722.noAsk=true := by simp only [n3722,Prim.noAsk,n379_pure,n3721_pure] <;> rfl
def n3723 : Prim := .comp n1 n3722
theorem n3723_pure : n3723.noAsk=true := by simp only [n3723,Prim.noAsk,n1_pure,n3722_pure] <;> rfl
def n3724 : Prim := .pair n1086 n3723
theorem n3724_pure : n3724.noAsk=true := by simp only [n3724,Prim.noAsk,n1086_pure,n3723_pure] <;> rfl
def n3725 : Prim := .pair n379 n3724
theorem n3725_pure : n3725.noAsk=true := by simp only [n3725,Prim.noAsk,n379_pure,n3724_pure] <;> rfl
def n3726 : Prim := .comp n1 n3725
theorem n3726_pure : n3726.noAsk=true := by simp only [n3726,Prim.noAsk,n1_pure,n3725_pure] <;> rfl
def n3727 : Prim := .pair n3567 n1151
theorem n3727_pure : n3727.noAsk=true := by simp only [n3727,Prim.noAsk,n3567_pure,n1151_pure] <;> rfl
def n3728 : Prim := .pair n110 n3727
theorem n3728_pure : n3728.noAsk=true := by simp only [n3728,Prim.noAsk,n110_pure,n3727_pure] <;> rfl
def n3729 : Prim := .comp n1 n3728
theorem n3729_pure : n3729.noAsk=true := by simp only [n3729,Prim.noAsk,n1_pure,n3728_pure] <;> rfl
def n3730 : Prim := .pair n3726 n3729
theorem n3730_pure : n3730.noAsk=true := by simp only [n3730,Prim.noAsk,n3726_pure,n3729_pure] <;> rfl
def n3731 : Prim := .pair n379 n3730
theorem n3731_pure : n3731.noAsk=true := by simp only [n3731,Prim.noAsk,n379_pure,n3730_pure] <;> rfl
def n3732 : Prim := .comp n1 n3731
theorem n3732_pure : n3732.noAsk=true := by simp only [n3732,Prim.noAsk,n1_pure,n3731_pure] <;> rfl
def n3733 : Prim := .pair n1080 n3732
theorem n3733_pure : n3733.noAsk=true := by simp only [n3733,Prim.noAsk,n1080_pure,n3732_pure] <;> rfl
def n3734 : Prim := .pair n379 n3733
theorem n3734_pure : n3734.noAsk=true := by simp only [n3734,Prim.noAsk,n379_pure,n3733_pure] <;> rfl
def n3735 : Prim := .comp n1 n3734
theorem n3735_pure : n3735.noAsk=true := by simp only [n3735,Prim.noAsk,n1_pure,n3734_pure] <;> rfl
def n3736 : Prim := .pair n3657 n3735
theorem n3736_pure : n3736.noAsk=true := by simp only [n3736,Prim.noAsk,n3657_pure,n3735_pure] <;> rfl
def n3737 : Prim := .pair n110 n3736
theorem n3737_pure : n3737.noAsk=true := by simp only [n3737,Prim.noAsk,n110_pure,n3736_pure] <;> rfl
def n3738 : Prim := .comp n1 n3737
theorem n3738_pure : n3738.noAsk=true := by simp only [n3738,Prim.noAsk,n1_pure,n3737_pure] <;> rfl
def n3739 : Prim := .pair n1074 n3738
theorem n3739_pure : n3739.noAsk=true := by simp only [n3739,Prim.noAsk,n1074_pure,n3738_pure] <;> rfl
def n3740 : Prim := .pair n379 n3739
theorem n3740_pure : n3740.noAsk=true := by simp only [n3740,Prim.noAsk,n379_pure,n3739_pure] <;> rfl
def n3741 : Prim := .comp n1 n3740
theorem n3741_pure : n3741.noAsk=true := by simp only [n3741,Prim.noAsk,n1_pure,n3740_pure] <;> rfl
def n3742 : Prim := .pair n1080 n3741
theorem n3742_pure : n3742.noAsk=true := by simp only [n3742,Prim.noAsk,n1080_pure,n3741_pure] <;> rfl
def n3743 : Prim := .pair n379 n3742
theorem n3743_pure : n3743.noAsk=true := by simp only [n3743,Prim.noAsk,n379_pure,n3742_pure] <;> rfl
def n3744 : Prim := .comp n1 n3743
theorem n3744_pure : n3744.noAsk=true := by simp only [n3744,Prim.noAsk,n1_pure,n3743_pure] <;> rfl
def n3745 : Prim := .pair n1050 n3744
theorem n3745_pure : n3745.noAsk=true := by simp only [n3745,Prim.noAsk,n1050_pure,n3744_pure] <;> rfl
def n3746 : Prim := .pair n110 n3745
theorem n3746_pure : n3746.noAsk=true := by simp only [n3746,Prim.noAsk,n110_pure,n3745_pure] <;> rfl
def n3747 : Prim := .comp n1 n3746
theorem n3747_pure : n3747.noAsk=true := by simp only [n3747,Prim.noAsk,n1_pure,n3746_pure] <;> rfl
def n3748 : Prim := .pair n3633 n3747
theorem n3748_pure : n3748.noAsk=true := by simp only [n3748,Prim.noAsk,n3633_pure,n3747_pure] <;> rfl
def n3749 : Prim := .pair n379 n3748
theorem n3749_pure : n3749.noAsk=true := by simp only [n3749,Prim.noAsk,n379_pure,n3748_pure] <;> rfl
def n3750 : Prim := .comp n1 n3749
theorem n3750_pure : n3750.noAsk=true := by simp only [n3750,Prim.noAsk,n1_pure,n3749_pure] <;> rfl
def n3751 : Prim := .pair n1056 n3741
theorem n3751_pure : n3751.noAsk=true := by simp only [n3751,Prim.noAsk,n1056_pure,n3741_pure] <;> rfl
def n3752 : Prim := .pair n379 n3751
theorem n3752_pure : n3752.noAsk=true := by simp only [n3752,Prim.noAsk,n379_pure,n3751_pure] <;> rfl
def n3753 : Prim := .comp n1 n3752
theorem n3753_pure : n3753.noAsk=true := by simp only [n3753,Prim.noAsk,n1_pure,n3752_pure] <;> rfl
def n3754 : Prim := .pair n1080 n3753
theorem n3754_pure : n3754.noAsk=true := by simp only [n3754,Prim.noAsk,n1080_pure,n3753_pure] <;> rfl
def n3755 : Prim := .pair n379 n3754
theorem n3755_pure : n3755.noAsk=true := by simp only [n3755,Prim.noAsk,n379_pure,n3754_pure] <;> rfl
def n3756 : Prim := .comp n1 n3755
theorem n3756_pure : n3756.noAsk=true := by simp only [n3756,Prim.noAsk,n1_pure,n3755_pure] <;> rfl
def n3757 : Prim := .pair n1050 n3756
theorem n3757_pure : n3757.noAsk=true := by simp only [n3757,Prim.noAsk,n1050_pure,n3756_pure] <;> rfl
def n3758 : Prim := .pair n110 n3757
theorem n3758_pure : n3758.noAsk=true := by simp only [n3758,Prim.noAsk,n110_pure,n3757_pure] <;> rfl
def n3759 : Prim := .comp n1 n3758
theorem n3759_pure : n3759.noAsk=true := by simp only [n3759,Prim.noAsk,n1_pure,n3758_pure] <;> rfl
def n3760 : Prim := .pair n1406 n3759
theorem n3760_pure : n3760.noAsk=true := by simp only [n3760,Prim.noAsk,n1406_pure,n3759_pure] <;> rfl
def n3761 : Prim := .pair n379 n3760
theorem n3761_pure : n3761.noAsk=true := by simp only [n3761,Prim.noAsk,n379_pure,n3760_pure] <;> rfl
def n3762 : Prim := .comp n1 n3761
theorem n3762_pure : n3762.noAsk=true := by simp only [n3762,Prim.noAsk,n1_pure,n3761_pure] <;> rfl
def n3763 : Prim := .pair n3750 n3762
theorem n3763_pure : n3763.noAsk=true := by simp only [n3763,Prim.noAsk,n3750_pure,n3762_pure] <;> rfl
def n3764 : Prim := .pair n110 n3763
theorem n3764_pure : n3764.noAsk=true := by simp only [n3764,Prim.noAsk,n110_pure,n3763_pure] <;> rfl
def n3765 : Prim := .comp n1 n3764
theorem n3765_pure : n3765.noAsk=true := by simp only [n3765,Prim.noAsk,n1_pure,n3764_pure] <;> rfl
def n3766 : Prim := .pair n1065 n3765
theorem n3766_pure : n3766.noAsk=true := by simp only [n3766,Prim.noAsk,n1065_pure,n3765_pure] <;> rfl
def n3767 : Prim := .pair n379 n3766
theorem n3767_pure : n3767.noAsk=true := by simp only [n3767,Prim.noAsk,n379_pure,n3766_pure] <;> rfl
def n3768 : Prim := .comp n1 n3767
theorem n3768_pure : n3768.noAsk=true := by simp only [n3768,Prim.noAsk,n1_pure,n3767_pure] <;> rfl
def n3769 : Prim := .pair n3768 n1045
theorem n3769_pure : n3769.noAsk=true := by simp only [n3769,Prim.noAsk,n3768_pure,n1045_pure] <;> rfl
def n3770 : Prim := .pair n379 n3769
theorem n3770_pure : n3770.noAsk=true := by simp only [n3770,Prim.noAsk,n379_pure,n3769_pure] <;> rfl
def n3771 : Prim := .comp n1 n3770
theorem n3771_pure : n3771.noAsk=true := by simp only [n3771,Prim.noAsk,n1_pure,n3770_pure] <;> rfl
def n3772 : Prim := .pair n1038 n3771
theorem n3772_pure : n3772.noAsk=true := by simp only [n3772,Prim.noAsk,n1038_pure,n3771_pure] <;> rfl
def n3773 : Prim := .pair n114 n3772
theorem n3773_pure : n3773.noAsk=true := by simp only [n3773,Prim.noAsk,n114_pure,n3772_pure] <;> rfl
def n3774 : Prim := .comp n1 n3773
theorem n3774_pure : n3774.noAsk=true := by simp only [n3774,Prim.noAsk,n1_pure,n3773_pure] <;> rfl
def n3775 : Prim := .pair n1056 n3597
theorem n3775_pure : n3775.noAsk=true := by simp only [n3775,Prim.noAsk,n1056_pure,n3597_pure] <;> rfl
def n3776 : Prim := .pair n379 n3775
theorem n3776_pure : n3776.noAsk=true := by simp only [n3776,Prim.noAsk,n379_pure,n3775_pure] <;> rfl
def n3777 : Prim := .comp n1 n3776
theorem n3777_pure : n3777.noAsk=true := by simp only [n3777,Prim.noAsk,n1_pure,n3776_pure] <;> rfl
def n3778 : Prim := .pair n1080 n3777
theorem n3778_pure : n3778.noAsk=true := by simp only [n3778,Prim.noAsk,n1080_pure,n3777_pure] <;> rfl
def n3779 : Prim := .pair n379 n3778
theorem n3779_pure : n3779.noAsk=true := by simp only [n3779,Prim.noAsk,n379_pure,n3778_pure] <;> rfl
def n3780 : Prim := .comp n1 n3779
theorem n3780_pure : n3780.noAsk=true := by simp only [n3780,Prim.noAsk,n1_pure,n3779_pure] <;> rfl
def n3781 : Prim := .pair n1050 n3780
theorem n3781_pure : n3781.noAsk=true := by simp only [n3781,Prim.noAsk,n1050_pure,n3780_pure] <;> rfl
def n3782 : Prim := .pair n110 n3781
theorem n3782_pure : n3782.noAsk=true := by simp only [n3782,Prim.noAsk,n110_pure,n3781_pure] <;> rfl
def n3783 : Prim := .comp n1 n3782
theorem n3783_pure : n3783.noAsk=true := by simp only [n3783,Prim.noAsk,n1_pure,n3782_pure] <;> rfl
def n3784 : Prim := .pair n3774 n3783
theorem n3784_pure : n3784.noAsk=true := by simp only [n3784,Prim.noAsk,n3774_pure,n3783_pure] <;> rfl
def n3785 : Prim := .pair n379 n3784
theorem n3785_pure : n3785.noAsk=true := by simp only [n3785,Prim.noAsk,n379_pure,n3784_pure] <;> rfl
def n3786 : Prim := .comp n1 n3785
theorem n3786_pure : n3786.noAsk=true := by simp only [n3786,Prim.noAsk,n1_pure,n3785_pure] <;> rfl
def n3787 : Prim := .pair n3606 n3786
theorem n3787_pure : n3787.noAsk=true := by simp only [n3787,Prim.noAsk,n3606_pure,n3786_pure] <;> rfl
def n3788 : Prim := .pair n110 n3787
theorem n3788_pure : n3788.noAsk=true := by simp only [n3788,Prim.noAsk,n110_pure,n3787_pure] <;> rfl
def n3789 : Prim := .comp n1 n3788
theorem n3789_pure : n3789.noAsk=true := by simp only [n3789,Prim.noAsk,n1_pure,n3788_pure] <;> rfl
def n3790 : Prim := .pair n1065 n3789
theorem n3790_pure : n3790.noAsk=true := by simp only [n3790,Prim.noAsk,n1065_pure,n3789_pure] <;> rfl
def n3791 : Prim := .pair n379 n3790
theorem n3791_pure : n3791.noAsk=true := by simp only [n3791,Prim.noAsk,n379_pure,n3790_pure] <;> rfl
def n3792 : Prim := .comp n1 n3791
theorem n3792_pure : n3792.noAsk=true := by simp only [n3792,Prim.noAsk,n1_pure,n3791_pure] <;> rfl
def n3793 : Prim := .pair n1050 n3792
theorem n3793_pure : n3793.noAsk=true := by simp only [n3793,Prim.noAsk,n1050_pure,n3792_pure] <;> rfl
def n3794 : Prim := .pair n110 n3793
theorem n3794_pure : n3794.noAsk=true := by simp only [n3794,Prim.noAsk,n110_pure,n3793_pure] <;> rfl
def n3795 : Prim := .comp n1 n3794
theorem n3795_pure : n3795.noAsk=true := by simp only [n3795,Prim.noAsk,n1_pure,n3794_pure] <;> rfl
def n3796 : Prim := .pair n1353 n3795
theorem n3796_pure : n3796.noAsk=true := by simp only [n3796,Prim.noAsk,n1353_pure,n3795_pure] <;> rfl
def n3797 : Prim := .pair n379 n3796
theorem n3797_pure : n3797.noAsk=true := by simp only [n3797,Prim.noAsk,n379_pure,n3796_pure] <;> rfl
def n3798 : Prim := .comp n1 n3797
theorem n3798_pure : n3798.noAsk=true := by simp only [n3798,Prim.noAsk,n1_pure,n3797_pure] <;> rfl
def n3799 : Prim := .pair n3798 n1045
theorem n3799_pure : n3799.noAsk=true := by simp only [n3799,Prim.noAsk,n3798_pure,n1045_pure] <;> rfl
def n3800 : Prim := .pair n379 n3799
theorem n3800_pure : n3800.noAsk=true := by simp only [n3800,Prim.noAsk,n379_pure,n3799_pure] <;> rfl
def n3801 : Prim := .comp n1 n3800
theorem n3801_pure : n3801.noAsk=true := by simp only [n3801,Prim.noAsk,n1_pure,n3800_pure] <;> rfl
def n3802 : Prim := .pair n1038 n3801
theorem n3802_pure : n3802.noAsk=true := by simp only [n3802,Prim.noAsk,n1038_pure,n3801_pure] <;> rfl
def n3803 : Prim := .pair n114 n3802
theorem n3803_pure : n3803.noAsk=true := by simp only [n3803,Prim.noAsk,n114_pure,n3802_pure] <;> rfl
def n3804 : Prim := .comp n1 n3803
theorem n3804_pure : n3804.noAsk=true := by simp only [n3804,Prim.noAsk,n1_pure,n3803_pure] <;> rfl
def n3805 : Prim := .pair n1080 n1098
theorem n3805_pure : n3805.noAsk=true := by simp only [n3805,Prim.noAsk,n1080_pure,n1098_pure] <;> rfl
def n3806 : Prim := .pair n379 n3805
theorem n3806_pure : n3806.noAsk=true := by simp only [n3806,Prim.noAsk,n379_pure,n3805_pure] <;> rfl
def n3807 : Prim := .comp n1 n3806
theorem n3807_pure : n3807.noAsk=true := by simp only [n3807,Prim.noAsk,n1_pure,n3806_pure] <;> rfl
def n3808 : Prim := .pair n1080 n3807
theorem n3808_pure : n3808.noAsk=true := by simp only [n3808,Prim.noAsk,n1080_pure,n3807_pure] <;> rfl
def n3809 : Prim := .pair n379 n3808
theorem n3809_pure : n3809.noAsk=true := by simp only [n3809,Prim.noAsk,n379_pure,n3808_pure] <;> rfl
def n3810 : Prim := .comp n1 n3809
theorem n3810_pure : n3810.noAsk=true := by simp only [n3810,Prim.noAsk,n1_pure,n3809_pure] <;> rfl
def n3811 : Prim := .pair n1092 n3810
theorem n3811_pure : n3811.noAsk=true := by simp only [n3811,Prim.noAsk,n1092_pure,n3810_pure] <;> rfl
def n3812 : Prim := .pair n110 n3811
theorem n3812_pure : n3812.noAsk=true := by simp only [n3812,Prim.noAsk,n110_pure,n3811_pure] <;> rfl
def n3813 : Prim := .comp n1 n3812
theorem n3813_pure : n3813.noAsk=true := by simp only [n3813,Prim.noAsk,n1_pure,n3812_pure] <;> rfl
def n3814 : Prim := .pair n1074 n3813
theorem n3814_pure : n3814.noAsk=true := by simp only [n3814,Prim.noAsk,n1074_pure,n3813_pure] <;> rfl
def n3815 : Prim := .pair n379 n3814
theorem n3815_pure : n3815.noAsk=true := by simp only [n3815,Prim.noAsk,n379_pure,n3814_pure] <;> rfl
def n3816 : Prim := .comp n1 n3815
theorem n3816_pure : n3816.noAsk=true := by simp only [n3816,Prim.noAsk,n1_pure,n3815_pure] <;> rfl
def n3817 : Prim := .pair n1080 n3816
theorem n3817_pure : n3817.noAsk=true := by simp only [n3817,Prim.noAsk,n1080_pure,n3816_pure] <;> rfl
def n3818 : Prim := .pair n379 n3817
theorem n3818_pure : n3818.noAsk=true := by simp only [n3818,Prim.noAsk,n379_pure,n3817_pure] <;> rfl
def n3819 : Prim := .comp n1 n3818
theorem n3819_pure : n3819.noAsk=true := by simp only [n3819,Prim.noAsk,n1_pure,n3818_pure] <;> rfl
def n3820 : Prim := .pair n1050 n3819
theorem n3820_pure : n3820.noAsk=true := by simp only [n3820,Prim.noAsk,n1050_pure,n3819_pure] <;> rfl
def n3821 : Prim := .pair n110 n3820
theorem n3821_pure : n3821.noAsk=true := by simp only [n3821,Prim.noAsk,n110_pure,n3820_pure] <;> rfl
def n3822 : Prim := .comp n1 n3821
theorem n3822_pure : n3822.noAsk=true := by simp only [n3822,Prim.noAsk,n1_pure,n3821_pure] <;> rfl
def n3823 : Prim := .pair n3804 n3822
theorem n3823_pure : n3823.noAsk=true := by simp only [n3823,Prim.noAsk,n3804_pure,n3822_pure] <;> rfl
def n3824 : Prim := .pair n379 n3823
theorem n3824_pure : n3824.noAsk=true := by simp only [n3824,Prim.noAsk,n379_pure,n3823_pure] <;> rfl
def n3825 : Prim := .comp n1 n3824
theorem n3825_pure : n3825.noAsk=true := by simp only [n3825,Prim.noAsk,n1_pure,n3824_pure] <;> rfl
def n3826 : Prim := .pair n1056 n3816
theorem n3826_pure : n3826.noAsk=true := by simp only [n3826,Prim.noAsk,n1056_pure,n3816_pure] <;> rfl
def n3827 : Prim := .pair n379 n3826
theorem n3827_pure : n3827.noAsk=true := by simp only [n3827,Prim.noAsk,n379_pure,n3826_pure] <;> rfl
def n3828 : Prim := .comp n1 n3827
theorem n3828_pure : n3828.noAsk=true := by simp only [n3828,Prim.noAsk,n1_pure,n3827_pure] <;> rfl
def n3829 : Prim := .pair n1080 n3828
theorem n3829_pure : n3829.noAsk=true := by simp only [n3829,Prim.noAsk,n1080_pure,n3828_pure] <;> rfl
def n3830 : Prim := .pair n379 n3829
theorem n3830_pure : n3830.noAsk=true := by simp only [n3830,Prim.noAsk,n379_pure,n3829_pure] <;> rfl
def n3831 : Prim := .comp n1 n3830
theorem n3831_pure : n3831.noAsk=true := by simp only [n3831,Prim.noAsk,n1_pure,n3830_pure] <;> rfl
def n3832 : Prim := .pair n1050 n3831
theorem n3832_pure : n3832.noAsk=true := by simp only [n3832,Prim.noAsk,n1050_pure,n3831_pure] <;> rfl
def n3833 : Prim := .pair n110 n3832
theorem n3833_pure : n3833.noAsk=true := by simp only [n3833,Prim.noAsk,n110_pure,n3832_pure] <;> rfl
def n3834 : Prim := .comp n1 n3833
theorem n3834_pure : n3834.noAsk=true := by simp only [n3834,Prim.noAsk,n1_pure,n3833_pure] <;> rfl
def n3835 : Prim := .pair n1760 n3834
theorem n3835_pure : n3835.noAsk=true := by simp only [n3835,Prim.noAsk,n1760_pure,n3834_pure] <;> rfl
def n3836 : Prim := .pair n379 n3835
theorem n3836_pure : n3836.noAsk=true := by simp only [n3836,Prim.noAsk,n379_pure,n3835_pure] <;> rfl
def n3837 : Prim := .comp n1 n3836
theorem n3837_pure : n3837.noAsk=true := by simp only [n3837,Prim.noAsk,n1_pure,n3836_pure] <;> rfl
def n3838 : Prim := .pair n3825 n3837
theorem n3838_pure : n3838.noAsk=true := by simp only [n3838,Prim.noAsk,n3825_pure,n3837_pure] <;> rfl
def n3839 : Prim := .pair n110 n3838
theorem n3839_pure : n3839.noAsk=true := by simp only [n3839,Prim.noAsk,n110_pure,n3838_pure] <;> rfl
def n3840 : Prim := .comp n1 n3839
theorem n3840_pure : n3840.noAsk=true := by simp only [n3840,Prim.noAsk,n1_pure,n3839_pure] <;> rfl
def n3841 : Prim := .pair n1065 n3840
theorem n3841_pure : n3841.noAsk=true := by simp only [n3841,Prim.noAsk,n1065_pure,n3840_pure] <;> rfl
def n3842 : Prim := .pair n379 n3841
theorem n3842_pure : n3842.noAsk=true := by simp only [n3842,Prim.noAsk,n379_pure,n3841_pure] <;> rfl
def n3843 : Prim := .comp n1 n3842
theorem n3843_pure : n3843.noAsk=true := by simp only [n3843,Prim.noAsk,n1_pure,n3842_pure] <;> rfl
def n3844 : Prim := .pair n3843 n1068
theorem n3844_pure : n3844.noAsk=true := by simp only [n3844,Prim.noAsk,n3843_pure,n1068_pure] <;> rfl
def n3845 : Prim := .pair n379 n3844
theorem n3845_pure : n3845.noAsk=true := by simp only [n3845,Prim.noAsk,n379_pure,n3844_pure] <;> rfl
def n3846 : Prim := .comp n1 n3845
theorem n3846_pure : n3846.noAsk=true := by simp only [n3846,Prim.noAsk,n1_pure,n3845_pure] <;> rfl
def n3847 : Prim := .pair n1189 n3846
theorem n3847_pure : n3847.noAsk=true := by simp only [n3847,Prim.noAsk,n1189_pure,n3846_pure] <;> rfl
def n3848 : Prim := .pair n114 n3847
theorem n3848_pure : n3848.noAsk=true := by simp only [n3848,Prim.noAsk,n114_pure,n3847_pure] <;> rfl
def n3849 : Prim := .comp n1 n3848
theorem n3849_pure : n3849.noAsk=true := by simp only [n3849,Prim.noAsk,n1_pure,n3848_pure] <;> rfl
def n3850 : Prim := .pair n110 n1063
theorem n3850_pure : n3850.noAsk=true := by simp only [n3850,Prim.noAsk,n110_pure,n1063_pure] <;> rfl
def n3851 : Prim := .comp n1 n3850
theorem n3851_pure : n3851.noAsk=true := by simp only [n3851,Prim.noAsk,n1_pure,n3850_pure] <;> rfl
def n3852 : Prim := .pair n3849 n3851
theorem n3852_pure : n3852.noAsk=true := by simp only [n3852,Prim.noAsk,n3849_pure,n3851_pure] <;> rfl
def n3853 : Prim := .pair n379 n3852
theorem n3853_pure : n3853.noAsk=true := by simp only [n3853,Prim.noAsk,n379_pure,n3852_pure] <;> rfl
def n3854 : Prim := .comp n1 n3853
theorem n3854_pure : n3854.noAsk=true := by simp only [n3854,Prim.noAsk,n1_pure,n3853_pure] <;> rfl
def n3855 : Prim := .pair n1050 n3854
theorem n3855_pure : n3855.noAsk=true := by simp only [n3855,Prim.noAsk,n1050_pure,n3854_pure] <;> rfl
def n3856 : Prim := .pair n110 n3855
theorem n3856_pure : n3856.noAsk=true := by simp only [n3856,Prim.noAsk,n110_pure,n3855_pure] <;> rfl
def n3857 : Prim := .comp n1 n3856
theorem n3857_pure : n3857.noAsk=true := by simp only [n3857,Prim.noAsk,n1_pure,n3856_pure] <;> rfl
def n3858 : Prim := .pair n1184 n3857
theorem n3858_pure : n3858.noAsk=true := by simp only [n3858,Prim.noAsk,n1184_pure,n3857_pure] <;> rfl
def n3859 : Prim := .pair n379 n3858
theorem n3859_pure : n3859.noAsk=true := by simp only [n3859,Prim.noAsk,n379_pure,n3858_pure] <;> rfl
def n3860 : Prim := .comp n1 n3859
theorem n3860_pure : n3860.noAsk=true := by simp only [n3860,Prim.noAsk,n1_pure,n3859_pure] <;> rfl
def n3861 : Prim := .pair n1227 n1284
theorem n3861_pure : n3861.noAsk=true := by simp only [n3861,Prim.noAsk,n1227_pure,n1284_pure] <;> rfl
def n3862 : Prim := .pair n379 n3861
theorem n3862_pure : n3862.noAsk=true := by simp only [n3862,Prim.noAsk,n379_pure,n3861_pure] <;> rfl
def n3863 : Prim := .comp n1 n3862
theorem n3863_pure : n3863.noAsk=true := by simp only [n3863,Prim.noAsk,n1_pure,n3862_pure] <;> rfl
def n3864 : Prim := .pair n1034 n3863
theorem n3864_pure : n3864.noAsk=true := by simp only [n3864,Prim.noAsk,n1034_pure,n3863_pure] <;> rfl
def n3865 : Prim := .pair n379 n3864
theorem n3865_pure : n3865.noAsk=true := by simp only [n3865,Prim.noAsk,n379_pure,n3864_pure] <;> rfl
def n3866 : Prim := .comp n1 n3865
theorem n3866_pure : n3866.noAsk=true := by simp only [n3866,Prim.noAsk,n1_pure,n3865_pure] <;> rfl
def n3867 : Prim := .pair n2056 n3866
theorem n3867_pure : n3867.noAsk=true := by simp only [n3867,Prim.noAsk,n2056_pure,n3866_pure] <;> rfl
def n3868 : Prim := .pair n379 n3867
theorem n3868_pure : n3868.noAsk=true := by simp only [n3868,Prim.noAsk,n379_pure,n3867_pure] <;> rfl
def n3869 : Prim := .comp n1 n3868
theorem n3869_pure : n3869.noAsk=true := by simp only [n3869,Prim.noAsk,n1_pure,n3868_pure] <;> rfl
def n3870 : Prim := .pair n3869 n1045
theorem n3870_pure : n3870.noAsk=true := by simp only [n3870,Prim.noAsk,n3869_pure,n1045_pure] <;> rfl
def n3871 : Prim := .pair n379 n3870
theorem n3871_pure : n3871.noAsk=true := by simp only [n3871,Prim.noAsk,n379_pure,n3870_pure] <;> rfl
def n3872 : Prim := .comp n1 n3871
theorem n3872_pure : n3872.noAsk=true := by simp only [n3872,Prim.noAsk,n1_pure,n3871_pure] <;> rfl
def n3873 : Prim := .pair n1038 n3872
theorem n3873_pure : n3873.noAsk=true := by simp only [n3873,Prim.noAsk,n1038_pure,n3872_pure] <;> rfl
def n3874 : Prim := .pair n114 n3873
theorem n3874_pure : n3874.noAsk=true := by simp only [n3874,Prim.noAsk,n114_pure,n3873_pure] <;> rfl
def n3875 : Prim := .comp n1 n3874
theorem n3875_pure : n3875.noAsk=true := by simp only [n3875,Prim.noAsk,n1_pure,n3874_pure] <;> rfl
def n3876 : Prim := .pair n3875 n3603
theorem n3876_pure : n3876.noAsk=true := by simp only [n3876,Prim.noAsk,n3875_pure,n3603_pure] <;> rfl
def n3877 : Prim := .pair n379 n3876
theorem n3877_pure : n3877.noAsk=true := by simp only [n3877,Prim.noAsk,n379_pure,n3876_pure] <;> rfl
def n3878 : Prim := .comp n1 n3877
theorem n3878_pure : n3878.noAsk=true := by simp only [n3878,Prim.noAsk,n1_pure,n3877_pure] <;> rfl
def n3879 : Prim := .pair n3510 n3615
theorem n3879_pure : n3879.noAsk=true := by simp only [n3879,Prim.noAsk,n3510_pure,n3615_pure] <;> rfl
def n3880 : Prim := .pair n110 n3879
theorem n3880_pure : n3880.noAsk=true := by simp only [n3880,Prim.noAsk,n110_pure,n3879_pure] <;> rfl
def n3881 : Prim := .comp n1 n3880
theorem n3881_pure : n3881.noAsk=true := by simp only [n3881,Prim.noAsk,n1_pure,n3880_pure] <;> rfl
def n3882 : Prim := .pair n1370 n3881
theorem n3882_pure : n3882.noAsk=true := by simp only [n3882,Prim.noAsk,n1370_pure,n3881_pure] <;> rfl
def n3883 : Prim := .pair n110 n3882
theorem n3883_pure : n3883.noAsk=true := by simp only [n3883,Prim.noAsk,n110_pure,n3882_pure] <;> rfl
def n3884 : Prim := .comp n1 n3883
theorem n3884_pure : n3884.noAsk=true := by simp only [n3884,Prim.noAsk,n1_pure,n3883_pure] <;> rfl
def n3885 : Prim := .pair n3507 n3884
theorem n3885_pure : n3885.noAsk=true := by simp only [n3885,Prim.noAsk,n3507_pure,n3884_pure] <;> rfl
def n3886 : Prim := .pair n379 n3885
theorem n3886_pure : n3886.noAsk=true := by simp only [n3886,Prim.noAsk,n379_pure,n3885_pure] <;> rfl
def n3887 : Prim := .comp n1 n3886
theorem n3887_pure : n3887.noAsk=true := by simp only [n3887,Prim.noAsk,n1_pure,n3886_pure] <;> rfl
def n3888 : Prim := .pair n1080 n3887
theorem n3888_pure : n3888.noAsk=true := by simp only [n3888,Prim.noAsk,n1080_pure,n3887_pure] <;> rfl
def n3889 : Prim := .pair n379 n3888
theorem n3889_pure : n3889.noAsk=true := by simp only [n3889,Prim.noAsk,n379_pure,n3888_pure] <;> rfl
def n3890 : Prim := .comp n1 n3889
theorem n3890_pure : n3890.noAsk=true := by simp only [n3890,Prim.noAsk,n1_pure,n3889_pure] <;> rfl
def n3891 : Prim := .pair n3890 n1045
theorem n3891_pure : n3891.noAsk=true := by simp only [n3891,Prim.noAsk,n3890_pure,n1045_pure] <;> rfl
def n3892 : Prim := .pair n379 n3891
theorem n3892_pure : n3892.noAsk=true := by simp only [n3892,Prim.noAsk,n379_pure,n3891_pure] <;> rfl
def n3893 : Prim := .comp n1 n3892
theorem n3893_pure : n3893.noAsk=true := by simp only [n3893,Prim.noAsk,n1_pure,n3892_pure] <;> rfl
def n3894 : Prim := .pair n1038 n3893
theorem n3894_pure : n3894.noAsk=true := by simp only [n3894,Prim.noAsk,n1038_pure,n3893_pure] <;> rfl
def n3895 : Prim := .pair n114 n3894
theorem n3895_pure : n3895.noAsk=true := by simp only [n3895,Prim.noAsk,n114_pure,n3894_pure] <;> rfl
def n3896 : Prim := .comp n1 n3895
theorem n3896_pure : n3896.noAsk=true := by simp only [n3896,Prim.noAsk,n1_pure,n3895_pure] <;> rfl
def n3897 : Prim := .pair n3896 n3747
theorem n3897_pure : n3897.noAsk=true := by simp only [n3897,Prim.noAsk,n3896_pure,n3747_pure] <;> rfl
def n3898 : Prim := .pair n379 n3897
theorem n3898_pure : n3898.noAsk=true := by simp only [n3898,Prim.noAsk,n379_pure,n3897_pure] <;> rfl
def n3899 : Prim := .comp n1 n3898
theorem n3899_pure : n3899.noAsk=true := by simp only [n3899,Prim.noAsk,n1_pure,n3898_pure] <;> rfl
def n3900 : Prim := .pair n3899 n3762
theorem n3900_pure : n3900.noAsk=true := by simp only [n3900,Prim.noAsk,n3899_pure,n3762_pure] <;> rfl
def n3901 : Prim := .pair n110 n3900
theorem n3901_pure : n3901.noAsk=true := by simp only [n3901,Prim.noAsk,n110_pure,n3900_pure] <;> rfl
def n3902 : Prim := .comp n1 n3901
theorem n3902_pure : n3902.noAsk=true := by simp only [n3902,Prim.noAsk,n1_pure,n3901_pure] <;> rfl
def n3903 : Prim := .pair n1065 n3902
theorem n3903_pure : n3903.noAsk=true := by simp only [n3903,Prim.noAsk,n1065_pure,n3902_pure] <;> rfl
def n3904 : Prim := .pair n379 n3903
theorem n3904_pure : n3904.noAsk=true := by simp only [n3904,Prim.noAsk,n379_pure,n3903_pure] <;> rfl
def n3905 : Prim := .comp n1 n3904
theorem n3905_pure : n3905.noAsk=true := by simp only [n3905,Prim.noAsk,n1_pure,n3904_pure] <;> rfl
def n3906 : Prim := .pair n3905 n1045
theorem n3906_pure : n3906.noAsk=true := by simp only [n3906,Prim.noAsk,n3905_pure,n1045_pure] <;> rfl
def n3907 : Prim := .pair n379 n3906
theorem n3907_pure : n3907.noAsk=true := by simp only [n3907,Prim.noAsk,n379_pure,n3906_pure] <;> rfl
def n3908 : Prim := .comp n1 n3907
theorem n3908_pure : n3908.noAsk=true := by simp only [n3908,Prim.noAsk,n1_pure,n3907_pure] <;> rfl
def n3909 : Prim := .pair n1038 n3908
theorem n3909_pure : n3909.noAsk=true := by simp only [n3909,Prim.noAsk,n1038_pure,n3908_pure] <;> rfl
def n3910 : Prim := .pair n114 n3909
theorem n3910_pure : n3910.noAsk=true := by simp only [n3910,Prim.noAsk,n114_pure,n3909_pure] <;> rfl
def n3911 : Prim := .comp n1 n3910
theorem n3911_pure : n3911.noAsk=true := by simp only [n3911,Prim.noAsk,n1_pure,n3910_pure] <;> rfl
def n3912 : Prim := .pair n3911 n3783
theorem n3912_pure : n3912.noAsk=true := by simp only [n3912,Prim.noAsk,n3911_pure,n3783_pure] <;> rfl
def n3913 : Prim := .pair n379 n3912
theorem n3913_pure : n3913.noAsk=true := by simp only [n3913,Prim.noAsk,n379_pure,n3912_pure] <;> rfl
def n3914 : Prim := .comp n1 n3913
theorem n3914_pure : n3914.noAsk=true := by simp only [n3914,Prim.noAsk,n1_pure,n3913_pure] <;> rfl
def n3915 : Prim := .pair n3878 n3914
theorem n3915_pure : n3915.noAsk=true := by simp only [n3915,Prim.noAsk,n3878_pure,n3914_pure] <;> rfl
def n3916 : Prim := .pair n110 n3915
theorem n3916_pure : n3916.noAsk=true := by simp only [n3916,Prim.noAsk,n110_pure,n3915_pure] <;> rfl
def n3917 : Prim := .comp n1 n3916
theorem n3917_pure : n3917.noAsk=true := by simp only [n3917,Prim.noAsk,n1_pure,n3916_pure] <;> rfl
def n3918 : Prim := .pair n1065 n3917
theorem n3918_pure : n3918.noAsk=true := by simp only [n3918,Prim.noAsk,n1065_pure,n3917_pure] <;> rfl
def n3919 : Prim := .pair n379 n3918
theorem n3919_pure : n3919.noAsk=true := by simp only [n3919,Prim.noAsk,n379_pure,n3918_pure] <;> rfl
def n3920 : Prim := .comp n1 n3919
theorem n3920_pure : n3920.noAsk=true := by simp only [n3920,Prim.noAsk,n1_pure,n3919_pure] <;> rfl
def n3921 : Prim := .pair n1050 n3920
theorem n3921_pure : n3921.noAsk=true := by simp only [n3921,Prim.noAsk,n1050_pure,n3920_pure] <;> rfl
def n3922 : Prim := .pair n110 n3921
theorem n3922_pure : n3922.noAsk=true := by simp only [n3922,Prim.noAsk,n110_pure,n3921_pure] <;> rfl
def n3923 : Prim := .comp n1 n3922
theorem n3923_pure : n3923.noAsk=true := by simp only [n3923,Prim.noAsk,n1_pure,n3922_pure] <;> rfl
def n3924 : Prim := .pair n1353 n3923
theorem n3924_pure : n3924.noAsk=true := by simp only [n3924,Prim.noAsk,n1353_pure,n3923_pure] <;> rfl
def n3925 : Prim := .pair n379 n3924
theorem n3925_pure : n3925.noAsk=true := by simp only [n3925,Prim.noAsk,n379_pure,n3924_pure] <;> rfl
def n3926 : Prim := .comp n1 n3925
theorem n3926_pure : n3926.noAsk=true := by simp only [n3926,Prim.noAsk,n1_pure,n3925_pure] <;> rfl
def n3927 : Prim := .pair n3926 n1045
theorem n3927_pure : n3927.noAsk=true := by simp only [n3927,Prim.noAsk,n3926_pure,n1045_pure] <;> rfl
def n3928 : Prim := .pair n379 n3927
theorem n3928_pure : n3928.noAsk=true := by simp only [n3928,Prim.noAsk,n379_pure,n3927_pure] <;> rfl
def n3929 : Prim := .comp n1 n3928
theorem n3929_pure : n3929.noAsk=true := by simp only [n3929,Prim.noAsk,n1_pure,n3928_pure] <;> rfl
def n3930 : Prim := .pair n1038 n3929
theorem n3930_pure : n3930.noAsk=true := by simp only [n3930,Prim.noAsk,n1038_pure,n3929_pure] <;> rfl
def n3931 : Prim := .pair n114 n3930
theorem n3931_pure : n3931.noAsk=true := by simp only [n3931,Prim.noAsk,n114_pure,n3930_pure] <;> rfl
def n3932 : Prim := .comp n1 n3931
theorem n3932_pure : n3932.noAsk=true := by simp only [n3932,Prim.noAsk,n1_pure,n3931_pure] <;> rfl
def n3933 : Prim := .pair n3932 n3822
theorem n3933_pure : n3933.noAsk=true := by simp only [n3933,Prim.noAsk,n3932_pure,n3822_pure] <;> rfl
def n3934 : Prim := .pair n379 n3933
theorem n3934_pure : n3934.noAsk=true := by simp only [n3934,Prim.noAsk,n379_pure,n3933_pure] <;> rfl
def n3935 : Prim := .comp n1 n3934
theorem n3935_pure : n3935.noAsk=true := by simp only [n3935,Prim.noAsk,n1_pure,n3934_pure] <;> rfl
def n3936 : Prim := .pair n3935 n3837
theorem n3936_pure : n3936.noAsk=true := by simp only [n3936,Prim.noAsk,n3935_pure,n3837_pure] <;> rfl
def n3937 : Prim := .pair n110 n3936
theorem n3937_pure : n3937.noAsk=true := by simp only [n3937,Prim.noAsk,n110_pure,n3936_pure] <;> rfl
def n3938 : Prim := .comp n1 n3937
theorem n3938_pure : n3938.noAsk=true := by simp only [n3938,Prim.noAsk,n1_pure,n3937_pure] <;> rfl
def n3939 : Prim := .pair n1065 n3938
theorem n3939_pure : n3939.noAsk=true := by simp only [n3939,Prim.noAsk,n1065_pure,n3938_pure] <;> rfl
def n3940 : Prim := .pair n379 n3939
theorem n3940_pure : n3940.noAsk=true := by simp only [n3940,Prim.noAsk,n379_pure,n3939_pure] <;> rfl
def n3941 : Prim := .comp n1 n3940
theorem n3941_pure : n3941.noAsk=true := by simp only [n3941,Prim.noAsk,n1_pure,n3940_pure] <;> rfl
def n3942 : Prim := .pair n3941 n1068
theorem n3942_pure : n3942.noAsk=true := by simp only [n3942,Prim.noAsk,n3941_pure,n1068_pure] <;> rfl
def n3943 : Prim := .pair n379 n3942
theorem n3943_pure : n3943.noAsk=true := by simp only [n3943,Prim.noAsk,n379_pure,n3942_pure] <;> rfl
def n3944 : Prim := .comp n1 n3943
theorem n3944_pure : n3944.noAsk=true := by simp only [n3944,Prim.noAsk,n1_pure,n3943_pure] <;> rfl
def n3945 : Prim := .pair n1189 n3944
theorem n3945_pure : n3945.noAsk=true := by simp only [n3945,Prim.noAsk,n1189_pure,n3944_pure] <;> rfl
def n3946 : Prim := .pair n114 n3945
theorem n3946_pure : n3946.noAsk=true := by simp only [n3946,Prim.noAsk,n114_pure,n3945_pure] <;> rfl
def n3947 : Prim := .comp n1 n3946
theorem n3947_pure : n3947.noAsk=true := by simp only [n3947,Prim.noAsk,n1_pure,n3946_pure] <;> rfl
def n3948 : Prim := .pair n3947 n3851
theorem n3948_pure : n3948.noAsk=true := by simp only [n3948,Prim.noAsk,n3947_pure,n3851_pure] <;> rfl
def n3949 : Prim := .pair n379 n3948
theorem n3949_pure : n3949.noAsk=true := by simp only [n3949,Prim.noAsk,n379_pure,n3948_pure] <;> rfl
def n3950 : Prim := .comp n1 n3949
theorem n3950_pure : n3950.noAsk=true := by simp only [n3950,Prim.noAsk,n1_pure,n3949_pure] <;> rfl
def n3951 : Prim := .pair n1050 n3950
theorem n3951_pure : n3951.noAsk=true := by simp only [n3951,Prim.noAsk,n1050_pure,n3950_pure] <;> rfl
def n3952 : Prim := .pair n110 n3951
theorem n3952_pure : n3952.noAsk=true := by simp only [n3952,Prim.noAsk,n110_pure,n3951_pure] <;> rfl
def n3953 : Prim := .comp n1 n3952
theorem n3953_pure : n3953.noAsk=true := by simp only [n3953,Prim.noAsk,n1_pure,n3952_pure] <;> rfl
def n3954 : Prim := .pair n1184 n3953
theorem n3954_pure : n3954.noAsk=true := by simp only [n3954,Prim.noAsk,n1184_pure,n3953_pure] <;> rfl
def n3955 : Prim := .pair n379 n3954
theorem n3955_pure : n3955.noAsk=true := by simp only [n3955,Prim.noAsk,n379_pure,n3954_pure] <;> rfl
def n3956 : Prim := .comp n1 n3955
theorem n3956_pure : n3956.noAsk=true := by simp only [n3956,Prim.noAsk,n1_pure,n3955_pure] <;> rfl
def n3957 : Prim := .pair n123 n3860
theorem n3957_pure : n3957.noAsk=true := by simp only [n3957,Prim.noAsk,n123_pure,n3860_pure] <;> rfl
def n3958 : Prim := .comp n1 n3957
theorem n3958_pure : n3958.noAsk=true := by simp only [n3958,Prim.noAsk,n1_pure,n3957_pure] <;> rfl
def n3959 : Prim := .comp n1037 n2
theorem n3959_pure : n3959.noAsk=true := by simp only [n3959,Prim.noAsk,n1037_pure,n2_pure] <;> rfl
def n3960 : Prim := .comp n1037 n3
theorem n3960_pure : n3960.noAsk=true := by simp only [n3960,Prim.noAsk,n1037_pure,n3_pure] <;> rfl
def n3961 : Prim := .pair n3959 n3960
theorem n3961_pure : n3961.noAsk=true := by simp only [n3961,Prim.noAsk,n3959_pure,n3960_pure] <;> rfl
def n3962 : Prim := .pair n110 n3961
theorem n3962_pure : n3962.noAsk=true := by simp only [n3962,Prim.noAsk,n110_pure,n3961_pure] <;> rfl
def n3963 : Prim := .comp n1 n3962
theorem n3963_pure : n3963.noAsk=true := by simp only [n3963,Prim.noAsk,n1_pure,n3962_pure] <;> rfl
def n3964 : Prim := .pair n3963 n1050
theorem n3964_pure : n3964.noAsk=true := by simp only [n3964,Prim.noAsk,n3963_pure,n1050_pure] <;> rfl
def n3965 : Prim := .pair n110 n3964
theorem n3965_pure : n3965.noAsk=true := by simp only [n3965,Prim.noAsk,n110_pure,n3964_pure] <;> rfl
def n3966 : Prim := .comp n1 n3965
theorem n3966_pure : n3966.noAsk=true := by simp only [n3966,Prim.noAsk,n1_pure,n3965_pure] <;> rfl
def n3967 : Prim := .pair n3958 n3966
theorem n3967_pure : n3967.noAsk=true := by simp only [n3967,Prim.noAsk,n3958_pure,n3966_pure] <;> rfl
def n3968 : Prim := .pair n379 n3967
theorem n3968_pure : n3968.noAsk=true := by simp only [n3968,Prim.noAsk,n379_pure,n3967_pure] <;> rfl
def n3969 : Prim := .comp n1 n3968
theorem n3969_pure : n3969.noAsk=true := by simp only [n3969,Prim.noAsk,n1_pure,n3968_pure] <;> rfl
def n3970 : Prim := .pair n123 n3956
theorem n3970_pure : n3970.noAsk=true := by simp only [n3970,Prim.noAsk,n123_pure,n3956_pure] <;> rfl
def n3971 : Prim := .comp n1 n3970
theorem n3971_pure : n3971.noAsk=true := by simp only [n3971,Prim.noAsk,n1_pure,n3970_pure] <;> rfl
def n3972 : Prim := .comp n1037 n5
theorem n3972_pure : n3972.noAsk=true := by simp only [n3972,Prim.noAsk,n1037_pure,n5_pure] <;> rfl
def n3973 : Prim := .pair n3972 n1050
theorem n3973_pure : n3973.noAsk=true := by simp only [n3973,Prim.noAsk,n3972_pure,n1050_pure] <;> rfl
def n3974 : Prim := .pair n110 n3973
theorem n3974_pure : n3974.noAsk=true := by simp only [n3974,Prim.noAsk,n110_pure,n3973_pure] <;> rfl
def n3975 : Prim := .comp n1 n3974
theorem n3975_pure : n3975.noAsk=true := by simp only [n3975,Prim.noAsk,n1_pure,n3974_pure] <;> rfl
def n3976 : Prim := .pair n3971 n3975
theorem n3976_pure : n3976.noAsk=true := by simp only [n3976,Prim.noAsk,n3971_pure,n3975_pure] <;> rfl
def n3977 : Prim := .pair n379 n3976
theorem n3977_pure : n3977.noAsk=true := by simp only [n3977,Prim.noAsk,n379_pure,n3976_pure] <;> rfl
def n3978 : Prim := .comp n1 n3977
theorem n3978_pure : n3978.noAsk=true := by simp only [n3978,Prim.noAsk,n1_pure,n3977_pure] <;> rfl
def n3979 : Prim := .pair n1370 n3516
theorem n3979_pure : n3979.noAsk=true := by simp only [n3979,Prim.noAsk,n1370_pure,n3516_pure] <;> rfl
def n3980 : Prim := .pair n110 n3979
theorem n3980_pure : n3980.noAsk=true := by simp only [n3980,Prim.noAsk,n110_pure,n3979_pure] <;> rfl
def n3981 : Prim := .comp n1 n3980
theorem n3981_pure : n3981.noAsk=true := by simp only [n3981,Prim.noAsk,n1_pure,n3980_pure] <;> rfl
def n3982 : Prim := .pair n1047 n1757
theorem n3982_pure : n3982.noAsk=true := by simp only [n3982,Prim.noAsk,n1047_pure,n1757_pure] <;> rfl
def n3983 : Prim := .pair n379 n3982
theorem n3983_pure : n3983.noAsk=true := by simp only [n3983,Prim.noAsk,n379_pure,n3982_pure] <;> rfl
def n3984 : Prim := .comp n1 n3983
theorem n3984_pure : n3984.noAsk=true := by simp only [n3984,Prim.noAsk,n1_pure,n3983_pure] <;> rfl
def n3985 : Prim := .pair n3984 n1047
theorem n3985_pure : n3985.noAsk=true := by simp only [n3985,Prim.noAsk,n3984_pure,n1047_pure] <;> rfl
def n3986 : Prim := .pair n110 n3985
theorem n3986_pure : n3986.noAsk=true := by simp only [n3986,Prim.noAsk,n110_pure,n3985_pure] <;> rfl
def n3987 : Prim := .comp n1 n3986
theorem n3987_pure : n3987.noAsk=true := by simp only [n3987,Prim.noAsk,n1_pure,n3986_pure] <;> rfl
def n3988 : Prim := .pair n1154 n3987
theorem n3988_pure : n3988.noAsk=true := by simp only [n3988,Prim.noAsk,n1154_pure,n3987_pure] <;> rfl
def n3989 : Prim := .pair n110 n3988
theorem n3989_pure : n3989.noAsk=true := by simp only [n3989,Prim.noAsk,n110_pure,n3988_pure] <;> rfl
def n3990 : Prim := .comp n1 n3989
theorem n3990_pure : n3990.noAsk=true := by simp only [n3990,Prim.noAsk,n1_pure,n3989_pure] <;> rfl
def n3991 : Prim := .pair n3981 n3990
theorem n3991_pure : n3991.noAsk=true := by simp only [n3991,Prim.noAsk,n3981_pure,n3990_pure] <;> rfl
def n3992 : Prim := .pair n110 n3991
theorem n3992_pure : n3992.noAsk=true := by simp only [n3992,Prim.noAsk,n110_pure,n3991_pure] <;> rfl
def n3993 : Prim := .comp n1 n3992
theorem n3993_pure : n3993.noAsk=true := by simp only [n3993,Prim.noAsk,n1_pure,n3992_pure] <;> rfl
def n3994 : Prim := .pair n3507 n3993
theorem n3994_pure : n3994.noAsk=true := by simp only [n3994,Prim.noAsk,n3507_pure,n3993_pure] <;> rfl
def n3995 : Prim := .pair n379 n3994
theorem n3995_pure : n3995.noAsk=true := by simp only [n3995,Prim.noAsk,n379_pure,n3994_pure] <;> rfl
def n3996 : Prim := .comp n1 n3995
theorem n3996_pure : n3996.noAsk=true := by simp only [n3996,Prim.noAsk,n1_pure,n3995_pure] <;> rfl
def n3997 : Prim := .pair n1080 n3996
theorem n3997_pure : n3997.noAsk=true := by simp only [n3997,Prim.noAsk,n1080_pure,n3996_pure] <;> rfl
def n3998 : Prim := .pair n379 n3997
theorem n3998_pure : n3998.noAsk=true := by simp only [n3998,Prim.noAsk,n379_pure,n3997_pure] <;> rfl
def n3999 : Prim := .comp n1 n3998
theorem n3999_pure : n3999.noAsk=true := by simp only [n3999,Prim.noAsk,n1_pure,n3998_pure] <;> rfl
def n4000 : Prim := .pair n1056 n3999
theorem n4000_pure : n4000.noAsk=true := by simp only [n4000,Prim.noAsk,n1056_pure,n3999_pure] <;> rfl
def n4001 : Prim := .pair n379 n4000
theorem n4001_pure : n4001.noAsk=true := by simp only [n4001,Prim.noAsk,n379_pure,n4000_pure] <;> rfl
def n4002 : Prim := .comp n1 n4001
theorem n4002_pure : n4002.noAsk=true := by simp only [n4002,Prim.noAsk,n1_pure,n4001_pure] <;> rfl
def n4003 : Prim := .pair n123 n4002
theorem n4003_pure : n4003.noAsk=true := by simp only [n4003,Prim.noAsk,n123_pure,n4002_pure] <;> rfl
def n4004 : Prim := .comp n1 n4003
theorem n4004_pure : n4004.noAsk=true := by simp only [n4004,Prim.noAsk,n1_pure,n4003_pure] <;> rfl
def n4005 : Prim := .pair n4004 n3975
theorem n4005_pure : n4005.noAsk=true := by simp only [n4005,Prim.noAsk,n4004_pure,n3975_pure] <;> rfl
def n4006 : Prim := .pair n379 n4005
theorem n4006_pure : n4006.noAsk=true := by simp only [n4006,Prim.noAsk,n379_pure,n4005_pure] <;> rfl
def n4007 : Prim := .comp n1 n4006
theorem n4007_pure : n4007.noAsk=true := by simp only [n4007,Prim.noAsk,n1_pure,n4006_pure] <;> rfl
def pred : Prim := n10
theorem pred_pure : pred.noAsk=true := n10_pure
def nonzero : Prim := n12
theorem nonzero_pure : nonzero.noAsk=true := n12_pure
def iszero : Prim := n14
theorem iszero_pure : iszero.noAsk=true := n14_pure
def add : Prim := n17
theorem add_pure : add.noAsk=true := n17_pure
def sub : Prim := n19
theorem sub_pure : sub.noAsk=true := n19_pure
def mul : Prim := n22
theorem mul_pure : mul.noAsk=true := n22_pure
def half : Prim := n32
theorem half_pure : half.noAsk=true := n32_pure
def parity : Prim := n33
theorem parity_pure : parity.noAsk=true := n33_pure
def double : Prim := n35
theorem double_pure : double.noAsk=true := n35_pure
def pow2 : Prim := n38
theorem pow2_pure : pow2.noAsk=true := n38_pure
def bitAt : Prim := n41
theorem bitAt_pure : bitAt.noAsk=true := n41_pure
def setBit : Prim := n58
theorem setBit_pure : setBit.noAsk=true := n58_pure
def maskSubset : Prim := n85
theorem maskSubset_pure : maskSubset.noAsk=true := n85_pure
def cons : Prim := n86
theorem cons_pure : cons.noAsk=true := n86_pure
def head : Prim := n87
theorem head_pure : head.noAsk=true := n87_pure
def tail : Prim := n88
theorem tail_pure : tail.noAsk=true := n88_pure
def validatorStep : Prim := n198
theorem validatorStep_pure : validatorStep.noAsk=true := n198_pure
def validIndex : Prim := n212
theorem validIndex_pure : validIndex.noAsk=true := n212_pure
def numericStep : Prim := n761
def boundedObserver : Prim := n805
def universalBody : Prim := n811
def universalReadout : Prim := n812
def checkerStepIndexed : Prim := n933
def checkerStepMembership : Prim := n979
def checkerIndexed : Prim := n952
def checkerMembership : Prim := n984
def finiteRuleBody : Prim := n992
def listNth : Prim := n995
theorem listNth_pure : listNth.noAsk=true := n995_pure
def quoteStep : Prim := n1033
theorem quoteStep_pure : quoteStep.noAsk=true := n1033_pure
def quoteTable : Prim := n1036
theorem quoteTable_pure : quoteTable.noAsk=true := n1036_pure
def quoteIndex : Prim := n1037
theorem quoteIndex_pure : quoteIndex.noAsk=true := n1037_pure
def uIndexProgram : Prim := n3969
theorem uIndexProgram_pure : uIndexProgram.noAsk=true := n3969_pure
def vIndexProgram : Prim := n3978
theorem vIndexProgram_pure : vIndexProgram.noAsk=true := n3978_pure
def finiteRuleIndexProgram : Prim := n4007
theorem finiteRuleIndexProgram_pure : finiteRuleIndexProgram.noAsk=true := n4007_pure
end EffectiveReceipts.Effective.Generated
