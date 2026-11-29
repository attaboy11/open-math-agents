// Coordinates from nobugchaos, LeftToSolve #43892.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=uint64_t;
constexpr int N=33;
constexpr U full=(U(1)<<N)-1;
const int Y[N]={0,-34269,-31003,-29904,-28804,-27703,-26601,-25498,-24429,-23329,-22228,-21131,-20030,-18930,-17819,-16720,-15620,-14519,-15373,-14267,-13162,-12053,-10948,-9842,-8747,-7640,-6534,-5429,-4406,-3300,-2195,-1091,12};
long det(int i,int j,int k){return long(j-i)*(Y[k]-Y[i])-long(k-i)*(Y[j]-Y[i]);}
